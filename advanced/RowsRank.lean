import RowsTail

/-! Tail ranks by closure and repeated letter images. The ambient space
can be the disjoint union of independent machines' scalar state columns. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
variable {A Q E : Type} [AddCommGroup E] [Module ℚ E]

structure Series (A Q E : Type) [AddCommGroup E] [Module ℚ E] where
  init : Q → ℚ
  letter : A → Module.End ℚ (Q → ℚ)
  project : (Q → ℚ) →ₗ[ℚ] E

namespace Series
variable (d : Series A Q E)

def column : List A → Q → ℚ
  | [] => d.init
  | a::v => d.letter a (column v)

def long (i : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {v | ∃ w, i ≤ w.length ∧ d.column w = v}

def band (i j : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {v | ∃ w, i ≤ w.length ∧ w.length ≤ i+j ∧ d.column w = v}

def imageSum (U : Submodule ℚ (Q → ℚ)) := ⨆ a, U.map (d.letter a)

theorem long_mono : Antitone d.long := by
  intro i j h
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,h.trans hw,rfl⟩

theorem band_mono (i : ℕ) : Monotone (d.band i) := by
  intro j k h
  apply Submodule.span_mono
  rintro _ ⟨w,lo,hi,rfl⟩
  exact ⟨w,lo,by omega,rfl⟩

theorem long_step (i : ℕ) : d.long (i+1) = d.imageSum (d.long i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,h,rfl⟩
    cases w with
    | nil => simp at h
    | cons a w =>
      apply Submodule.mem_iSup_of_mem a
      exact Submodule.mem_map.mpr ⟨d.column w,Submodule.subset_span ⟨w,Nat.le_of_succ_le_succ h,rfl⟩,rfl⟩
  · apply iSup_le
    intro a
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,h,rfl⟩
    exact Submodule.subset_span ⟨a::w,Nat.succ_le_succ h,rfl⟩

theorem band_step (i j : ℕ) : d.band (i+1) j = d.imageSum (d.band i j) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,h,g,rfl⟩
    cases w with
    | nil => simp at h
    | cons a w =>
      rw [List.length_cons] at h g
      apply Submodule.mem_iSup_of_mem a
      exact Submodule.mem_map.mpr ⟨d.column w,Submodule.subset_span ⟨w,by omega,by omega,rfl⟩,rfl⟩
  · apply iSup_le
    intro a
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,h,g,rfl⟩
    exact Submodule.subset_span ⟨a::w,Nat.succ_le_succ h,by rw [List.length_cons]; omega,rfl⟩

theorem band_closed (j : ℕ) (eq : d.band 0 j = d.band 0 (j+1)) :
    d.long 0 ≤ d.band 0 j := by
  have closed (a : A) : (d.band 0 j).map (d.letter a) ≤ d.band 0 j := by
    refine le_trans (le_iSup (fun b => (d.band 0 j).map (d.letter b)) a) ?_
    rw [← imageSum,← band_step]
    refine le_trans ?_ eq.ge
    apply Submodule.span_mono
    rintro _ ⟨w,_,hi,rfl⟩
    exact ⟨w,Nat.zero_le _,by omega,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,rfl⟩
  induction w with
  | nil => exact Submodule.subset_span ⟨[],le_rfl,Nat.zero_le _,rfl⟩
  | cons a w ih => exact closed a (Submodule.mem_map.mpr ⟨_,ih (Nat.zero_le _),rfl⟩)

variable [Fintype Q]

theorem dimension_bound (U : Submodule ℚ (Q → ℚ)) :
    Module.finrank ℚ U ≤ Fintype.card Q := by
  simpa only [Module.finrank_pi] using U.finrank_le

theorem finite_closure : d.long 0 = d.band 0 (Fintype.card Q) := by
  apply le_antisymm
  · by_contra miss
    have inc (j : ℕ) (le : j ≤ Fintype.card Q) : d.band 0 j < d.band 0 (j+1) := by
      apply lt_of_le_of_ne (d.band_mono 0 (Nat.le_succ _))
      exact fun e => miss ((d.band_closed j e).trans (d.band_mono 0 le))
    have many (j : ℕ) (le : j ≤ Fintype.card Q + 1) :
        j ≤ Module.finrank ℚ (d.band 0 j) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Submodule.finrank_lt_finrank_of_lt (inc j (by omega))))
    exact Nat.not_succ_le_self _ ((many _ le_rfl).trans (dimension_bound _))
  · apply Submodule.span_mono
    rintro _ ⟨w,h,_,rfl⟩
    exact ⟨w,h,rfl⟩

theorem short_span (i : ℕ) : d.long i = d.band i (Fintype.card Q) := by
  induction i with
  | zero => exact d.finite_closure
  | succ i ih => rw [long_step,band_step,ih]

omit [Fintype Q] in
theorem long_plateau (i : ℕ) (eq : d.long i = d.long (i+1)) (j : ℕ) (le : i ≤ j) :
    d.long j = d.long i := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [long_step,ih,← long_step,← eq]

theorem stable (i : ℕ) : d.long i = d.long (min i (Fintype.card Q)) := by
  by_cases le : i ≤ Fintype.card Q
  · rw [min_eq_left le]
  rw [min_eq_right (le_of_not_ge le)]
  by_contra bad
  have dec (j : ℕ) (h : j ≤ Fintype.card Q) : d.long (j+1) < d.long j := by
    apply lt_of_le_of_ne (d.long_mono (Nat.le_succ _))
    intro e
    exact bad ((d.long_plateau j e.symm i (by omega)).trans
      (d.long_plateau j e.symm _ h).symm)
  have dim (j : ℕ) (h : j ≤ Fintype.card Q + 1) :
      j + Module.finrank ℚ (d.long j) ≤ Fintype.card Q := by
    induction j with
    | zero => simpa using dimension_bound (d.long 0)
    | succ j ih =>
      have lt := Submodule.finrank_lt_finrank_of_lt (dec j (by omega))
      have prev := ih (by omega)
      omega
  have := dim _ le_rfl
  omega

variable (f : List A → E)

def Computes : Prop := ∀ w, d.project (d.column w) = eta f w

omit [Fintype Q] in
theorem tail_project (ok : d.Computes f) (K : ℕ) :
    tailSpace f K = (d.long (K+1)).map d.project := by
  rw [long,Submodule.map_span,tailSpace]
  congr 1
  ext x
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨_,⟨w,h,rfl⟩,ok w⟩
  · rintro ⟨_,⟨w,h,rfl⟩,rfl⟩
    exact ⟨w,h,(ok w).symm⟩

theorem tail_short (ok : d.Computes f) (K : ℕ) :
    tailSpace f K = Submodule.span ℚ
      {v | ∃ w, K < w.length ∧ w.length ≤ K+1+Fintype.card Q ∧ eta f w = v} := by
  rw [d.tail_project f ok,d.short_span,band,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨w,h,g,rfl⟩,rfl⟩
    exact ⟨w,h,g,(ok w).symm⟩
  · rintro ⟨w,h,g,rfl⟩
    exact ⟨_,⟨w,h,g,rfl⟩,ok w⟩

theorem rank_algorithm (ok : d.Computes f) (K : ℕ) :
    rho f K = Module.finrank ℚ
      (((d.imageSum)^[min (K+1) (Fintype.card Q)]
        (d.band 0 (Fintype.card Q))).map d.project) := by
  have rec (j : ℕ) : d.long j = (d.imageSum)^[j] (d.band 0 (Fintype.card Q)) := by
    induction j with
    | zero => exact d.finite_closure
    | succ j ih => rw [long_step,ih,Function.iterate_succ_apply']
  rw [rho,d.tail_project f ok,d.stable,rec]

end Series
end
end SSM.Rows
#print axioms SSM.Rows.Series.long_step
#print axioms SSM.Rows.Series.short_span
#print axioms SSM.Rows.Series.stable
#print axioms SSM.Rows.Series.rank_algorithm
