import RowsOutputFinal

/-! Unit-cost token minimization with explicit segmentation witnesses.
The histogram only enters when converting values at readout. -/
namespace SSM.Rows
open SSM.Exposed SSM.Window
noncomputable section
open scoped Classical
variable {I A : Type} {L K : ℕ}

namespace Dictionary
variable (d : Dictionary A L)

def Segments (w : List A) (k : ℕ) :=
  ∃ ts : Batch A, (∀ t ∈ ts, d.token t) ∧ ts.flatten = w ∧ ts.length = k

theorem size_legal (ts : Batch A) (h : ∀ t ∈ ts, d.token t) : ts.length ≤ ts.flatten.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have p := (d.bounds t (h t (by simp))).1
    have q := ih (fun u hu => h u (by simp [hu]))
    rw [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem segments_iff (w : List A) (k : ℕ) :
    d.Segments w k ↔ ∃ n, d.Parse w n ∧ n+k = w.length := by
  constructor
  · rintro ⟨ts,h,rfl,rfl⟩
    have eq := Nat.sub_add_cancel (d.size_legal ts h)
    exact ⟨_,(d.parse_tokens).mpr ⟨ts,h,rfl,eq⟩,eq⟩
  · rintro ⟨n,hp,e⟩
    obtain ⟨ts,h,hw,he⟩ := d.parse_tokens.mp hp
    exact ⟨ts,h,hw,by omega⟩

def tokens (w : List A) := w.length - d.best w

theorem least_tokens (w : List A) : IsLeast {k | d.Segments w k} (d.tokens w) := by
  have b := d.best_bound w
  refine ⟨(d.segments_iff _ _).mpr ⟨_,(d.optimal w).1,by unfold tokens; omega⟩,?_⟩
  intro k hk
  obtain ⟨n,hp,e⟩ := (d.segments_iff w k).mp hk
  have le := (d.optimal w).2 hp
  unfold tokens
  omega

/-- Each row chooses its own segmentation. No token crosses a separator. -/
inductive BatchCost : Batch A → ℕ → Prop where
  | nil : BatchCost [] 0
  | cons {w xs k m} : d.Segments w k → BatchCost xs m → BatchCost (w::xs) (k+m)

theorem least_batch (xs : Batch A) :
    IsLeast {k | d.BatchCost xs k} (score d.tokens xs) := by
  induction xs with
  | nil =>
    refine ⟨.nil,?_⟩
    exact fun _ _ => Nat.zero_le _
  | cons w xs ih =>
    refine ⟨.cons (d.least_tokens w).1 ih.1,?_⟩
    intro k hk
    change d.BatchCost _ _ at hk
    cases hk with
    | cons h g => exact Nat.add_le_add ((d.least_tokens w).2 h) (ih.2 g)

theorem complement (xs : Batch A) :
    score d.savings xs + ((score d.tokens xs : ℕ) : ℤ) = (letters xs : ℤ) := by
  induction xs with
  | nil => simp [score,letters]
  | cons w xs ih =>
    change d.savings w + score d.savings xs + ((d.tokens w + score d.tokens xs : ℕ) : ℤ) =
      ((w.length + letters xs : ℕ) : ℤ)
    have b := d.best_bound w
    unfold savings tokens at *
    omega

end Dictionary

variable [Fintype A]
def textLength (t : Table A) := ∑ a : A, t [a]

theorem textLength_hist (pos : 0 < K) (w : List A) :
    textLength (hist K w) = w.length := by
  induction w with
  | nil => simp [textLength,hist,occurs]
  | cons a w ih =>
    have eq : ∀ b : A, hist K (a::w) [b] = (if b = a then 1 else 0) + hist K w [b] := by
      intro b
      simp [hist,occurs,List.prefix_iff_eq_take,show 1 ≤ K from pos]
    unfold textLength at *
    simp only [eq,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

theorem textLength_pooled (pos : 0 < K) (xs : Batch A) :
    textLength (pooled K xs) = letters xs := by
  induction xs with
  | nil => simp [textLength,pooled,letters]
  | cons w xs ih =>
    change textLength (hist K w + pooled K xs) = w.length + letters xs
    rw [← ih,← textLength_hist pos w]
    simp [textLength,Finset.sum_add_distrib]

namespace Menu
variable (d : I → Dictionary A L)
def costs (w : Stream A) (i : I) := score (d i).tokens (rows w)

def Cheapest (f : I → ℕ) (i : I) := ∀ j, f i ≤ f j
def Minimum (f : I → ℕ) (k : ℕ) := ∃ i, Cheapest f i ∧ f i = k
def Minimizers (f : I → ℕ) (B : Set I) := ∀ i, i ∈ B ↔ Cheapest f i

omit [Fintype A] in
theorem cost_identity (w : Stream A) (i : I) :
    values d w i + (costs d w i : ℤ) = (letters (rows w) : ℤ) := (d i).complement _

omit [Fintype A] in
theorem wins_iff_cheapest (w : Stream A) (i : I) :
    Separation.Wins (values d w) i ↔ Cheapest (costs d w) i := by
  apply forall_congr'
  intro j
  have := cost_identity d w i
  have := cost_identity d w j
  omega

omit [Fintype A] in
theorem winners_iff_minimizers (w : Stream A) (B : Set I) :
    System.Winners (values d w) B ↔ Minimizers (costs d w) B := by
  simp only [System.Winners,Minimizers,wins_iff_cheapest]

theorem minimum_of_value (pos : 0 < K) (w : Stream A) (v : ℤ)
    (h : System.Value (values d w) v) :
    Minimum (costs d w) ((textLength (pooled K (rows w)) : ℤ) - v).toNat := by
  obtain ⟨i,hi,rfl⟩ := h
  rw [textLength_pooled pos]
  refine ⟨i,(wins_iff_cheapest d w i).mp hi,?_⟩
  have := cost_identity d w i
  omega

theorem value_of_minimum (pos : 0 < K) (w : Stream A) (k : ℕ)
    (h : Minimum (costs d w) k) :
    System.Value (values d w) ((textLength (pooled K (rows w)) : ℤ) - k) := by
  obtain ⟨i,hi,rfl⟩ := h
  rw [textLength_pooled pos]
  exact ⟨i,(wins_iff_cheapest d w i).mpr hi,eq_sub_of_add_eq (cost_identity d w i)⟩

end Menu
end
end SSM.Rows
#print axioms SSM.Rows.Dictionary.least_tokens
#print axioms SSM.Rows.Dictionary.least_batch
#print axioms SSM.Rows.textLength_pooled
#print axioms SSM.Rows.Menu.minimum_of_value
#print axioms SSM.Rows.Menu.value_of_minimum
