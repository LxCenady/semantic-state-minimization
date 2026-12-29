import OrderedWire

/-! The direct colex adapter for a nonempty list of distinct cells.
Cell indices start at zero. The weak cuts are the dual of those indices. -/
namespace SSM.OrderedWorkload.Wire
open List Runs
variable {B : Type} [DecidableEq B] [Inhabited B] {m n : ℕ}

def indexRank (m n : ℕ) (f : Fin n → ℕ) : ℕ :=
  if h : (∀ i j, i ≤ j → f i ≤ f j) ∧ (∀ j, f j ≤ m) then
    let side : Chain m n := ⟨f,fun {i j} => h.1 i j,h.2⟩
    side.dual.rank
  else (n+m).choose m

def cutRank (s y : List B) : ℕ :=
  indexRank (s.length-1) y.length (fun j => s.idxOf (y.get j))

def letters (s : List B) (b : Chain m n) :=
  List.ofFn fun j => s[b j]?.getD default

def colex (s : List B) (n : ℕ) : Book B :=
  let m := s.length-1
  ⟨n,(n+m).choose m,fun r => letters s (Chain.unrank n m r).dual,cutRank s⟩

theorem index_side (b : Chain m n) {k : ℕ} (eq : k = n) (f : Fin k → ℕ)
    (hf : ∀ i, f i = b (Fin.cast eq i)) : indexRank m k f = b.dual.rank := by
  subst k
  have he : f = b.atIdx := funext hf
  subst f
  rw [indexRank,dif_pos (And.intro (fun i j => @b.mono i j) b.bound)]

theorem cuts_letters (s : List B) (nodup : s.Nodup) (len : s.length = m+1)
    (b : Chain m n) : cutRank s (letters s b) = b.dual.rank := by
  rw [cutRank,len,Nat.add_sub_cancel]
  apply index_side b (show (letters s b).length = n from length_ofFn)
  intro i
  unfold letters at *
  rw [get_ofFn]
  let j := Fin.cast (show (letters s b).length = n from length_ofFn) i
  have hj : b j < s.length := by rw [len]; exact Nat.lt_succ_of_le (b.bound j)
  change s.idxOf (s[b j]?.getD default) = b j
  rw [List.getElem?_eq_getElem hj,Option.getD_some,idxOf_getElem nodup]

omit [DecidableEq B] in
theorem letters_eq (s : List B) (b : Chain m n)
    (i : Fin n → Fin s.length) (h : ∀ j, (i j).val = b j) :
    letters s b = List.ofFn (s.get ∘ i) := by
  apply congrArg List.ofFn
  funext j
  rw [Function.comp_apply,get_eq_getElem,← h j,List.getElem?_eq_getElem (i j).isLt]
  rfl

theorem letters_iff (s : List B) (len : s.length = m+1) (y : List B) :
    Feasible s n y ↔ ∃ b : Chain m n, letters s b = y := by
  have e := Runs.image_iff (n:=n) s.get y
  rw [List.ofFn_get] at e
  rw [Feasible,← e]
  constructor
  · rintro ⟨i,h,rfl⟩
    let b : Chain m n := ⟨fun j => (i j).val,fun _ _ g => h g,
      fun j => Nat.le_of_lt_succ ((i j).isLt.trans_eq len)⟩
    exact ⟨b,letters_eq s b i (fun _ => rfl)⟩
  · rintro ⟨b,rfl⟩
    let i := fun j => (⟨b j,by rw [len]; exact Nat.lt_succ_of_le (b.bound j)⟩ : Fin s.length)
    exact ⟨i,fun _ _ h => b.mono h,(letters_eq s b i (fun _ => rfl)).symm⟩

theorem colex_exact (s : List B) (n : ℕ) (nonempty : s ≠ []) (nodup : s.Nodup) :
    Exact (colex s n) (Feasible s n) := by
  let k := s.length-1
  have len : s.length = k+1 := (Nat.sub_add_cancel (List.length_pos_of_ne_nil nonempty)).symm
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro y hy
    obtain ⟨b,rfl⟩ := (letters_iff s len y).mp hy
    change cutRank s (letters s b) < (n+k).choose k ∧
      letters s (Chain.unrank n k (cutRank s (letters s b))).dual = letters s b
    have e : Chain.unrank n k b.dual.rank = b.dual := (Chain.colex n k).symm_apply_apply b.dual
    rw [cuts_letters s nodup len,e,Chain.dual_dual]
    exact ⟨b.dual.rank_lt,rfl⟩
  · intro i hi
    let b := (Chain.unrank n k i).dual
    change Feasible s n (letters s b) ∧ cutRank s (letters s b) = i
    refine ⟨(letters_iff s len _).mpr ⟨b,rfl⟩,?_⟩
    rw [cuts_letters s nodup len,show b.dual = _ from Chain.dual_dual _,Chain.rank_unrank _ _ _ hi]

def automatic (s : List B) (n : ℕ) : Book B :=
  if s.isEmpty || !decide s.Nodup then runs s n else colex s n

variable [Fintype B]

theorem auto_exact (s : List B) (n : ℕ) : Exact (automatic s n) (Feasible s n) := by
  rw [automatic]
  split
  · exact runs_exact _ _
  · rename_i h
    simp at h
    exact colex_exact _ _ h.1 h.2

def auto_to_runs (s : List B) (n : ℕ) :
    Fin (automatic (compress s) n).states ≃ Fin (runs (compress s) n).states :=
  permutation (auto_exact _ _) (runs_exact _ _)

theorem auto_size (s : List B) (n : ℕ) :
    (automatic (compress s) n).states = Runs.imageCount (compress s) n :=
  equal_states (auto_exact _ _) (runs_exact _ _)

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.cuts_letters
#print axioms SSM.OrderedWorkload.Wire.colex_exact
#print axioms SSM.OrderedWorkload.Wire.auto_to_runs
