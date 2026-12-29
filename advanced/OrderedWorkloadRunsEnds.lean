import OrderedWorkloadRunsCount

/-! Within a fixed reduced word, positive run lengths are exactly strict
internal boundaries. Positions are zero-based last indices of nonfinal runs. -/
namespace SSM.OrderedWorkload.Runs
open List
variable {A : Type} [DecidableEq A] {n m : ℕ}

def ends (i : ℕ) : List A → List ℕ
  | [] => []
  | [ _ ] => []
  | a::b::w =>
    if a = b then ends (i+1) (b::w) else i :: ends (i+1) (b::w)

theorem ends_bounds (i : ℕ) (w : List A) :
    ∀ j ∈ ends i w, i ≤ j ∧ j + 1 < i + w.length := by
  induction w generalizing i with
  | nil => simp [ends]
  | cons a w ih =>
    cases w with
    | nil => simp [ends]
    | cons b w =>
      have h : ∀ j ∈ ends (i+1) (b::w), i ≤ j ∧ j + 1 < i + (a::b::w).length := by
        intro j hj
        obtain ⟨l,r⟩ := ih (i+1) j hj
        simp only [length_cons] at *
        omega
      rw [ends]
      split
      · exact h
      · rw [forall_mem_cons]
        exact ⟨⟨le_rfl,by simp only [length_cons]; omega⟩,h⟩

theorem ends_sorted (i : ℕ) (w : List A) : (ends i w).Sorted (· < ·) := by
  induction w generalizing i with
  | nil => simp [ends]
  | cons a w ih =>
    cases w with
    | nil => simp [ends]
    | cons b w =>
      rw [ends]
      split
      · exact ih _
      · exact List.sorted_cons.mpr ⟨fun j hj => (ends_bounds (i+1) (b::w) j hj).1,ih _⟩

theorem ends_length (i : ℕ) (a : A) (w : List A) :
    (compress (a::w)).length = (ends i (a::w)).length + 1 := by
  induction w generalizing i a with
  | nil => simp [compress,ends]
  | cons b w ih =>
    rw [compress,ends]
    by_cases h : a = b
    · subst a
      simpa using ih (i+1) b
    · simp [h,Ne.symm h,ih (i+1) b]

/-- Consume one output position at a time. Only an internal boundary advances
the reduced word and the list of remaining boundaries. -/
def restore : ℕ → ℕ → List A → List ℕ → List A
  | 0, _, _, _ => []
  | _+1, _, [], _ => []
  | n+1, i, a::u, p =>
    if p.head? = some i then a :: restore n (i+1) u p.tail
    else a :: restore n (i+1) (a::u) p

theorem restore_ends (i : ℕ) (w : List A) :
    restore w.length i (compress w) (ends i w) = w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => simp [compress,ends,restore]
    | cons b w =>
      rw [length_cons,compress,ends]
      by_cases h : a = b
      · subst a
        have no : (ends (i+1) (b::w)).head? ≠ some i := by
          intro e
          have lower := ends_bounds (i+1) (b::w) i (List.mem_of_mem_head? e)
          omega
        have head := head_compress (b::w)
        obtain ⟨u,eq⟩ : ∃ u, compress (b::w) = b::u := List.head?_eq_some_iff.mp head
        have ind := ih (i+1)
        rw [eq] at ind
        simp only [head?_cons,if_true,eq,restore,if_neg no,ind]
      · simp only [head?_cons,Option.some.injEq,if_neg h,if_neg (Ne.symm h),
          restore,if_true,tail_cons,ih]

theorem shift_mono {f : Fin m → ℕ} (strict : StrictMono f) :
    Monotone (fun i => f i - i.val) := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have h := strict (Fin.castSucc_lt_succ i)
    change f i.castSucc - i.val ≤ f i.succ - (i.val+1)
    omega

theorem shift_floor {f : Fin m → ℕ} (strict : StrictMono f) (i : Fin m) : i.val ≤ f i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := strict (Fin.castSucc_lt_succ i)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

def shift {f : Fin m → ℕ} (strict : StrictMono f) (bd : ∀ i, f i < n) : Chain (n-m) m where
  atIdx i := f i - i.val
  mono := shift_mono strict
  bound i := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      have h := shift_mono strict (Fin.le_last i)
      have hlast := bd (Fin.last m)
      simp only [Fin.val_last] at h
      omega

theorem unshift {f : Fin m → ℕ} (strict : StrictMono f) (bd : ∀ i, f i < n) (i : Fin m) :
    shift strict bd i + i.val = f i := Nat.sub_add_cancel (shift_floor strict i)

variable [Fintype A] {a : A} {u : List A}

abbrev Expansion (n : ℕ) (a : A) (u : List A) := ↥(fiber (n+1) (a::u))

namespace Expansion

variable (w : Expansion n a u)

theorem size : w.val.length = n+1 := ((mem_fiber _ _ _).mp w.property).1
theorem shape : compress w.val = a::u := ((mem_fiber _ _ _).mp w.property).2

include w in
theorem fit : u.length ≤ n := by
  have h := (compress_sublist w.val).length_le
  rw [shape w,size w,List.length_cons] at h
  omega

theorem extent : (ends 0 w.val).length = u.length := by
  have h := shape w
  cases e : w.val with
  | nil => rw [e] at h; contradiction
  | cons b v =>
    have hc := ends_length 0 b v
    rw [e] at h
    rw [h,List.length_cons] at hc
    omega

def pos (i : Fin u.length) : ℕ := (ends 0 w.val).get (Fin.cast (extent w).symm i)

theorem pos_strict : StrictMono (pos w) := by
  intro i j h
  apply (ends_sorted 0 w.val).get_strictMono
  exact h

theorem pos_bound (i : Fin u.length) : pos w i < n := by
  have h := (ends_bounds 0 w.val (pos w i) (List.get_mem _ _)).2
  rw [size w] at h
  omega

def gaps : Chain (n-u.length) u.length := shift (pos_strict w) (pos_bound w)

theorem gaps_at (i : Fin u.length) : gaps w i + i.val = pos w i :=
  unshift (pos_strict w) (pos_bound w) i

def rank : Fin (n.choose u.length) :=
  ⟨(gaps w).rank,by
    have h := (gaps w).rank_lt
    rwa [Nat.sub_add_cancel (fit w)] at h⟩

theorem rank_formula :
    (rank w).val = ∑ i : Fin u.length, (pos w i).choose (i.val+1) := by
  change (gaps w).rank = _
  unfold Chain.rank
  simp only [gaps_at]

def decode (n : ℕ) (a : A) (u : List A) (r : ℕ) : List A :=
  let b := Chain.unrank (n-u.length) u.length r
  restore (n+1) 0 (a::u) (List.ofFn (fun i => b i + i.val))

theorem decode_rank : decode n a u (rank w).val = w.val := by
  have inv : Chain.unrank (n-u.length) u.length (rank w).val = gaps w :=
    (Chain.colex (n-u.length) u.length).symm_apply_apply (gaps w)
  have positions : List.ofFn (pos w) = ends 0 w.val := by
    unfold pos
    exact (List.ofFn_congr (extent w) (ends 0 w.val).get).symm.trans (List.ofFn_get _)
  unfold decode
  simp only [inv,gaps_at,positions]
  simpa only [size w,shape w] using restore_ends 0 w.val

theorem bijective (n : ℕ) (a : A) (u : List A) (reduced : (a::u).Chain' (· ≠ ·)) :
    Function.Bijective (rank (n:=n) (a:=a) (u:=u)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← decode_rank x,h,decode_rank y]
  · unfold Expansion
    rw [Fintype.card_coe,fiber_card n a u reduced,Fintype.card_fin]

def colex (n : ℕ) (a : A) (u : List A) (reduced : (a::u).Chain' (· ≠ ·)) :
    Expansion n a u ≃ Fin (n.choose u.length) where
  toFun := rank
  invFun r := ⟨decode n a u r.val,by
    obtain ⟨x,rfl⟩ := (bijective n a u reduced).2 r
    rw [decode_rank]
    exact x.property⟩
  left_inv w := Subtype.ext (decode_rank w)
  right_inv r := by
    obtain ⟨x,rfl⟩ := (bijective n a u reduced).2 r
    exact congrArg rank (Subtype.ext (decode_rank x))

end Expansion
end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.restore_ends
#print axioms SSM.OrderedWorkload.Runs.Expansion.rank_formula
#print axioms SSM.OrderedWorkload.Runs.Expansion.colex
