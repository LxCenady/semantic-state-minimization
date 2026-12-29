import OrderedWorkloadRunsCodec
import OrderedWorkloadRunsEnds

/-! A single executable bijection for all attainable words, in increasing
run count, then earliest-embedding order, then colex order of internal ends. -/
namespace SSM.OrderedWorkload.Runs
open List
variable {A : Type} [DecidableEq A]

/-- Here n is the number of possible internal cut positions, one less
than the number of rows. Block k represents k+1 runs. -/
def offset (s : List A) (n k : ℕ) := ∑ j ∈ Finset.range k, D s (j+1) * n.choose j

theorem offset_succ (s : List A) (n k : ℕ) :
    offset s n (k+1) = offset s n k + D s (k+1) * n.choose k := Finset.sum_range_succ _ _

theorem offset_mono (s : List A) (n : ℕ) : Monotone (offset s n) :=
  monotone_nat_of_le_succ fun k => by rw [offset_succ]; exact Nat.le_add_right _ _

theorem offset_total (s : List A) (n : ℕ) :
    offset s n (min (n+1) s.length) = imageCount s (n+1) := by
  rw [imageCount,offset]
  apply Finset.sum_subset (Finset.range_mono (min_le_right _ _))
  intro j hj hn
  rw [Finset.mem_range] at hj hn
  rw [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.mul_zero]

def findBlock (s : List A) (n r : ℕ) :=
  Nat.findGreatest (fun j => offset s n j ≤ r) (min (n+1) s.length)

theorem findBlock_eq (s : List A) (n k r : ℕ) (fit : k < min (n+1) s.length)
    (lo : offset s n k ≤ r) (hi : r < offset s n (k+1)) :
    findBlock s n r = k := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨fit.le,fun _ => lo,?_⟩
  intro j hj _
  exact not_le_of_gt (hi.trans_le (offset_mono s n hj))

def subsetRank (p : List ℕ) : ℕ :=
  ∑ i : Fin p.length, (p.get i).choose (i.val+1)

def rank (s : List A) : ℕ → List A → ℕ
  | 0, _ => 0
  | n+1, w =>
    let u := compress w
    let k := u.length - 1
    offset s n k + (blockRank s ∅ (k+1) u * n.choose k + subsetRank (ends 0 w))

def unrank (s : List A) : ℕ → ℕ → List A
  | 0, _ => []
  | n+1, r =>
    let k := findBlock s n r
    let rem := r - offset s n k
    match blockUnrank s ∅ (k+1) (rem / n.choose k) with
    | [] => []
    | a::u => Expansion.decode n a u (rem % n.choose k)

theorem packing (s : List A) (n k x y : ℕ) (fit : k < min (n+1) s.length)
    (hx : x < D s (k+1)) (hy : y < n.choose k) :
    let r := offset s n k + (x * n.choose k + y)
    r < imageCount s (n+1) ∧ findBlock s n r = k ∧
      (r - offset s n k) / n.choose k = x ∧ (r - offset s n k) % n.choose k = y := by
  dsimp only
  have h : x * n.choose k + y < (x+1) * n.choose k := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hy _
  have hi : offset s n k + (x * n.choose k + y) < offset s n (k+1) := by
    rw [offset_succ]
    exact Nat.add_lt_add_left (h.trans_le (Nat.mul_le_mul_right _ hx)) _
  rw [Nat.add_sub_cancel_left]
  refine ⟨?_,findBlock_eq _ _ _ _ fit (Nat.le_add_right _ _) hi,
    Nat.div_eq_of_lt_le (Nat.le_add_right _ _) h,?_⟩
  · rw [← offset_total]
    exact hi.trans_le (offset_mono s n fit)
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]

variable [Fintype A]

theorem subsetRank_ends {n : ℕ} {a : A} {u : List A} (w : Expansion n a u) :
    subsetRank (ends 0 w.val) = (Expansion.rank w).val := by
  rw [Expansion.rank_formula,subsetRank]
  exact Fintype.sum_equiv (finCongr (Expansion.extent w)) _ _ (fun i => rfl)

theorem pack_ok (s : List A) (n : ℕ) (a : A) (u : List A) (w : Expansion n a u)
    (sub : a::u <+ s) :
    rank s (n+1) w.val < imageCount s (n+1) ∧
      unrank s (n+1) (rank s (n+1) w.val) = w.val := by
  have reduced := compressed w.val
  rw [Expansion.shape w] at reduced
  have hw : a::u ∈ allowed s ∅ (u.length+1) := by
    rw [allowed_all,mem_pool]
    exact ⟨sub,rfl,reduced⟩
  obtain ⟨bound,inv⟩ := block_ok _ _ _ _ hw
  rw [allowed_all,pool_D] at bound
  have fit : u.length < min (n+1) s.length :=
    lt_min (Nat.lt_succ_of_le (Expansion.fit w)) sub.length_le
  obtain ⟨h,hk,hx,hy⟩ := packing s n u.length _ _ fit bound (Expansion.rank w).isLt
  simp only [rank,Expansion.shape w,List.length_cons,Nat.add_sub_cancel,subsetRank_ends w]
  refine ⟨h,?_⟩
  simp only [unrank,hk,hx,inv,hy,Expansion.decode_rank]

theorem rank_ok (s : List A) (n : ℕ) (w : List A) (hw : w ∈ reachable s n) :
    rank s n w < imageCount s n ∧ unrank s n (rank s n w) = w := by
  cases n with
  | zero =>
    rw [reachable_zero,Finset.mem_singleton] at hw
    subst w
    simp [rank,imageCount,unrank]
  | succ n =>
    obtain ⟨len,hs⟩ := (mem_reachable _ _ _).mp hw
    cases h : compress w with
    | nil =>
      rw [(compress_nil w).mp h] at len
      simp at len
    | cons a u =>
      rw [h] at hs
      exact pack_ok s n a u ⟨w,(mem_fiber _ _ _).mpr ⟨len,h⟩⟩ hs

def index (s : List A) (n : ℕ) (w : ↥(reachable s n)) : Fin (imageCount s n) :=
  ⟨_,(rank_ok s n w.val w.property).1⟩

theorem index_bijective (s : List A) (n : ℕ) : Function.Bijective (index s n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have e : rank s n x.val = rank s n y.val := congrArg Fin.val h
    exact Subtype.ext ((rank_ok s n x.val x.property).2.symm.trans
      ((congrArg (unrank s n) e).trans (rank_ok s n y.val y.property).2))
  · rw [Fintype.card_coe,reachable_card,Fintype.card_fin]

def codec (s : List A) (n : ℕ) : ↥(reachable s n) ≃ Fin (imageCount s n) where
  toFun := index s n
  invFun r := ⟨unrank s n r.val,by
    obtain ⟨x,rfl⟩ := (index_bijective s n).2 r
    change unrank s n (rank s n x.val) ∈ _
    rw [(rank_ok s n x.val x.property).2]
    exact x.property⟩
  left_inv x := Subtype.ext (rank_ok s n x.val x.property).2
  right_inv r := by
    obtain ⟨x,rfl⟩ := (index_bijective s n).2 r
    exact congrArg (index s n) (Subtype.ext (rank_ok s n x.val x.property).2)

theorem reachable_compress (s : List A) (n : ℕ) :
    reachable (compress s) n = reachable s n := by
  ext w
  have e : compress w ∈ pool (compress s) (compress w).length ↔
      compress w ∈ pool s (compress w).length := by rw [pool_compress]
  rw [mem_reachable,mem_reachable]
  exact and_congr_right (fun _ => by simpa only [mem_pool,compressed,and_true] using e)

namespace Workload
variable {K V : Type} [LinearOrder V] {r m n : ℕ}
variable (q : Workload V r m) (key : Fin n → K)

/-- Merge adjacent cells once, before ranking any word. -/
def pattern := compress (List.ofFn q.signature)

def encode (x : Snapshot V n) : Fin (imageCount q.pattern n) :=
  codec q.pattern n ⟨q.word x,by
    rw [pattern,reachable_compress]
    exact (q.symbol x).property⟩

theorem encode_onto : Function.Surjective (q.encode (n:=n)) := by
  intro z
  obtain ⟨⟨w,h⟩,rfl⟩ := (codec q.pattern n).surjective z
  have hw : w ∈ reachable (List.ofFn q.signature) n := by
    rw [pattern,reachable_compress] at h
    exact h
  obtain ⟨x,hx⟩ := (q.word_iff w).mpr ((mem_reachable _ _ _).mp hw)
  exact ⟨x,congrArg (codec q.pattern n) (Subtype.ext hx)⟩

theorem recover (x : Snapshot V n) :
    unrank q.pattern n (q.encode x).val = q.word x := by
  refine (rank_ok q.pattern n (q.word x) ?_).2
  rw [pattern,reachable_compress]
  exact (q.symbol x).property

def readCode (code : Fin (imageCount q.pattern n)) (i : Fin m) : List K :=
  let w := unrank q.pattern n code.val
  ((List.finRange n).filter (fun j => (w[j.val]?.map (fun a => a i)).getD false)).map key

theorem read_encode (x : Snapshot V n) :
    q.readCode key (q.encode x) = q.answer key x := by
  funext i
  simp only [readCode,recover,word,answer]
  congr 1
  apply List.filter_congr
  intro j _
  simp [List.getElem?_eq_getElem (show j.val < (List.ofFn (q.pass ∘ x.val)).length by simp)]

theorem same_iff_encode (inj : Function.Injective key) (x y : Snapshot V n) :
    q.Same key x y ↔ q.encode x = q.encode y := by
  rw [same_iff_word _ _ inj]
  constructor
  · intro h
    exact congrArg (codec q.pattern n) (Subtype.ext h)
  · intro h
    rw [← recover,← recover,h]

end Workload
end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.offset_total
#print axioms SSM.OrderedWorkload.Runs.rank_ok
#print axioms SSM.OrderedWorkload.Runs.codec
#print axioms SSM.OrderedWorkload.Runs.Workload.encode_onto
#print axioms SSM.OrderedWorkload.Runs.Workload.same_iff_encode
#print axioms SSM.OrderedWorkload.Runs.Workload.read_encode
