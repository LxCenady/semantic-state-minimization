import ExposedHist

/-! The highest-order histogram and the trailing context recover all
shorter nonempty substring counts. -/
namespace SSM.Exposed
noncomputable section
open scoped Classical
variable {A : Type} {x y v : List A} {K : ℕ}

theorem suffix_snoc_iff (v w : List A) (a b : A) :
    v++[b] <:+ w++[a] ↔ v <:+ w ∧ b = a := by
  rw [suffix_eq,suffix_eq]
  simp only [List.length_append,List.length_cons,List.length_nil,past_snoc]
  constructor
  · intro eq
    have h := congrArg List.reverse eq
    simpa [and_comm] using h
  · rintro ⟨h,e⟩
    exact congrArg₂ List.append h (congrArg (fun i => [i]) e)

variable [Fintype A]

theorem extensions (pos : 0 < v.length) (w : List A) :
    occurs v w = (∑ b : A, occurs (v++[b]) w) + (if v <:+ w then 1 else 0) := by
  induction w using List.reverseRecOn with
  | nil =>
    have ne : ¬v <:+ [] := fun h => (not_lt_of_ge h.length_le) pos
    simp [occurs,ne]
  | append_singleton w a ih =>
    rw [occurs_snoc pos,ih]
    have h (b : A) : occurs (v++[b]) (w++[a]) =
        occurs (v++[b]) w + (if b = a then (if v <:+ w then 1 else 0) else 0) := by
      rw [occurs_snoc (by simp)]
      simp only [suffix_snoc_iff]
      by_cases e : b = a <;> simp [e]
    simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

theorem agree_of_top (len : x.length = y.length) (tail : past (K-1) x = past (K-1) y)
    (top : ∀ v : List A, v.length = K → occurs v x = occurs v y) : Agree K x y := by
  refine ⟨len,hist_eq_iff.mpr ?_,tail⟩
  intro v pos le
  generalize e : K - v.length = n
  induction n generalizing v with
  | zero => exact top v (by omega)
  | succ n ih =>
    have suf : (v <:+ x) ↔ v <:+ y := by
      rw [suffix_eq,suffix_eq,past_mono tail (show v.length ≤ K-1 by omega)]
    have h (b : A) : occurs (v++[b]) x = occurs (v++[b]) y :=
      ih _ (by simp) (by simp; omega) (by simp; omega)
    rw [extensions pos x,extensions pos y]
    simp only [h,suf]

theorem match_of_top (len : x.length = y.length) (front : x.take (K-1) = y.take (K-1))
    (tail : past (K-1) x = past (K-1) y)
    (top : ∀ v : List A, v.length = K → occurs v x = occurs v y) : Match K x y :=
  ⟨agree_of_top len tail top,front⟩

end
end SSM.Exposed
#print axioms SSM.Exposed.match_of_top
