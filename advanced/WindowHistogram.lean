import ExposedHist

/-! Endpoint differences evaluated against the actual overlapping histogram.
All identities are additive-group statements, before any error estimates. -/
namespace SSM.Window
open SSM.Exposed
noncomputable section
open scoped Classical

variable {A E : Type} [AddCommGroup E]
abbrev Table (A : Type) := List A → ℕ

def delta (f : List A → E) (v : List A) := f v - f v.tail
def eta (f : List A → E) (v : List A) := delta f v - delta f v.dropLast

theorem eta_expansion (f : List A → E) (v : List A) :
    eta f v = f v - f v.dropLast - f v.tail + f v.dropLast.tail := by
  unfold eta delta
  abel

theorem eta_singleton (f : List A → E) (zero : f [] = 0) (a : A) :
    eta f [a] = f [a] := by simp [eta,delta,zero]

def words (A : Type) [Fintype A] (k : ℕ) : Finset (List A) :=
  (Finset.univ : Finset (Fin k → A)).image List.ofFn

theorem mem_words [Fintype A] (v : List A) (k : ℕ) : v ∈ words A k ↔ v.length = k := by
  rw [words,Finset.mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨v.get,Finset.mem_univ _,List.ofFn_get v⟩

variable [Fintype A] (f : List A → E)

/-- One length including all overlapping occurrences. -/
def layer (j : ℕ) (h : Table A) := ∑ v ∈ words A j, h v • eta f v

def table (k : ℕ) (h : Table A) := ∑ j ∈ Finset.range k, layer f (j+1) h

def numerator (K : ℕ) (h : Table A) := ∑ j ∈ Finset.range K, table f (j+1) h

theorem layer_add (j : ℕ) (h t : Table A) :
    layer f j (h+t) = layer f j h + layer f j t := by
  simp [layer,add_smul,Finset.sum_add_distrib]

theorem table_add (k : ℕ) (h t : Table A) :
    table f k (h+t) = table f k h + table f k t := by
  simp only [table,layer_add,Finset.sum_add_distrib]

theorem numerator_add (K : ℕ) (h t : Table A) :
    numerator f K (h+t) = numerator f K h + numerator f K t := by
  simp only [numerator,table_add,Finset.sum_add_distrib]

/-- Each length ℓ has exactly K+1−ℓ copies in the numerator. -/
theorem weights (K : ℕ) (h : Table A) :
    numerator f K h = ∑ j ∈ Finset.range K, (K-j) • layer f (j+1) h := by
  induction K with
  | zero => simp [numerator]
  | succ K ih =>
    have e : numerator f (K+1) h = numerator f K h + table f (K+1) h :=
      Finset.sum_range_succ _ _
    rw [e,ih,table,Finset.sum_range_succ _ K,Finset.sum_range_succ _ K]
    simp only [Nat.add_sub_cancel_left,one_smul]
    rw [← add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show K+1-j = (K-j)+1 by omega,add_smul,one_smul]

theorem layer_cons {j K : ℕ} (le : j+1 ≤ K) (a : A) (x : List A) :
    layer f (j+1) (hist K (a::x)) - layer f (j+1) (hist K x) =
      delta f ((a::x).take (j+1)) - delta f ((a::x).take j) := by
  rw [layer,layer,← Finset.sum_sub_distrib]
  have split (v : List A) (hv : v ∈ words A (j+1)) :
      hist K (a::x) v • eta f v - hist K x v • eta f v =
        if v = (a::x).take (j+1) then eta f v else 0 := by
    have len := (mem_words _ _).mp hv
    have ok : 1 ≤ v.length ∧ v.length ≤ K := by omega
    rw [hist,hist,if_pos ok,if_pos ok,occurs,add_smul,add_sub_cancel_right]
    simp only [List.prefix_iff_eq_take,len]
    split <;> simp
  rw [Finset.sum_congr rfl split,Finset.sum_ite_eq']
  simp only [mem_words,List.length_take]
  by_cases h : j+1 ≤ (a::x).length
  · rw [min_eq_left h,if_pos rfl,eta,List.dropLast_eq_take,List.length_take,
      min_eq_left h,Nat.add_sub_cancel,List.take_take,min_eq_left (Nat.le_succ _)]
  · rw [min_eq_right (le_of_not_ge h),if_neg (by omega),
      List.take_of_length_le (by omega : (a::x).length ≤ j+1),
      List.take_of_length_le (by omega : (a::x).length ≤ j),sub_self]

theorem table_cons {k K : ℕ} (le : k ≤ K) (a : A) (x : List A) :
    table f k (hist K (a::x)) - table f k (hist K x) = delta f ((a::x).take k) := by
  rw [table,table,← Finset.sum_sub_distrib]
  have e := Finset.sum_range_sub (fun j => delta f ((a::x).take j)) k
  have z : delta f ((a::x).take 0) = 0 := sub_self _
  rw [z,sub_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro j hj
  exact layer_cons f (le_trans (Finset.mem_range.mp hj) le) a x

theorem table_nil (k K : ℕ) : table f k (hist K ([] : List A)) = 0 := by
  simp [table,layer,hist,occurs]

theorem full (zero : f [] = 0) {k K : ℕ} (le : k ≤ K) (x : List A) (len : x.length ≤ k) :
    table f k (hist K x) = f x := by
  induction x with
  | nil => rw [table_nil,zero]
  | cons a x ih =>
    have e := table_cons f le a x
    rw [List.take_of_length_le len,ih (by simp at len; omega),delta,List.tail_cons] at e
    exact sub_left_injective e

end
end SSM.Window
#print axioms SSM.Window.weights
#print axioms SSM.Window.table_cons
#print axioms SSM.Window.full
