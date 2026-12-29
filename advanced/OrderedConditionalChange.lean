import OrderedConditionalOptimal

/-! The change code is a bijection from compatible fresh ordinary ranks to
the exact conditional interval. Both endpoints here use the general
run-count order of Runs.codec. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {V : Type} [LinearOrder V] {r m p : ℕ}
variable (q : Workload V r m) (d : Workload V r p) (n : ℕ)

abbrev Ordinary := Fin (imageCount q.pattern n)
def wordOf (c : Ordinary q n) := Runs.unrank q.pattern n c.val

theorem wordOf_encode (z : Snapshot V n) : wordOf q n (q.encode z) = q.word z := q.recover z

theorem encode_wordOf (c : Ordinary q n) :
    Runs.rank q.pattern n (wordOf q n c) = c.val := by
  obtain ⟨z,rfl⟩ := q.encode_onto c
  rw [wordOf_encode]
  rfl

variable (c : Ordinary q n)
def extra := count (pattern q d) (wordOf q n c)
def CanSave (f : Ordinary d n) := ∃ z : Snapshot V n, q.encode z = c ∧ d.encode z = f

theorem wordOf_length : (wordOf q n c).length = n := by
  obtain ⟨z,rfl⟩ := q.encode_onto c
  rw [wordOf_encode,Workload.word,List.length_ofFn]

theorem canSave_iff (same : q.band = d.band) (f : Ordinary d n) :
    CanSave q d n c f ↔ Compat (pattern q d) (wordOf q n c) (wordOf d n f) := by
  rw [compat_iff q d same _ _ (wordOf_length _ _ _)]
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨z,(wordOf_encode q n z).symm,(wordOf_encode d n z).symm⟩
  · rintro ⟨z,hq,hd⟩
    refine ⟨z,Fin.ext ?_,Fin.ext ?_⟩
    · change Runs.rank q.pattern n (q.word z) = _
      rw [hq,encode_wordOf]
    · change Runs.rank d.pattern n (d.word z) = _
      rw [hd,encode_wordOf]

theorem ordinary_exists (same : q.band = d.band) (y : List (Fin p → Bool))
    (hy : Compat (pattern q d) (wordOf q n c) y) :
    ∃ f, CanSave q d n c f ∧ wordOf d n f = y ∧ f.val = Runs.rank d.pattern n y := by
  obtain ⟨z,_,hz⟩ := (compat_iff q d same _ _ (wordOf_length q n c)).mp hy
  subst y
  refine ⟨d.encode z,(canSave_iff _ _ _ _ same _).mpr ?_,wordOf_encode d n z,rfl⟩
  rwa [wordOf_encode]

def saveWord (same : q.band = d.band) (y : {y // Compat (pattern q d) (wordOf q n c) y}) :
    {f // CanSave q d n c f} := by
  have h := ordinary_exists q d n c same y.val y.property
  have lo : Runs.rank d.pattern n y.val < imageCount d.pattern n := by
    obtain ⟨f,_,_,he⟩ := h
    rw [← he]
    exact f.isLt
  refine ⟨⟨_,lo⟩,?_⟩
  obtain ⟨f,hf,_,he⟩ := h
  exact (show f = ⟨_,lo⟩ from Fin.ext he) ▸ hf

def targets (same : q.band = d.band) :
    {f // CanSave q d n c f} ≃ {y // Compat (pattern q d) (wordOf q n c) y} where
  toFun f := ⟨wordOf d n f.val,(canSave_iff _ _ _ _ same _).mp f.property⟩
  invFun := saveWord q d n c same
  left_inv f := Subtype.ext (Fin.ext (encode_wordOf _ _ _))
  right_inv y := by
    obtain ⟨f,_,hw,he⟩ := ordinary_exists q d n c same y.val y.property
    apply Subtype.ext
    exact (congrArg (wordOf d n)
      (show (saveWord q d n c same y).val = f from Fin.ext he.symm)).trans hw

def change (same : q.band = d.band) :
    {f // CanSave q d n c f} ≃ Fin (extra q d n c) :=
  (targets q d n c same).trans (codec _ _)

theorem bounds (same : q.band = d.band) :
    0 < extra q d n c ∧ extra q d n c ≤ imageCount d.pattern n := by
  let e := change q d n c same
  constructor
  · obtain ⟨z,hz⟩ := q.encode_onto c
    exact Nat.zero_lt_of_lt (e ⟨d.encode z,z,hz,rfl⟩).isLt
  · have h := Fintype.card_le_of_injective (Subtype.val ∘ e.symm)
      (Subtype.val_injective.comp e.symm.injective)
    simpa only [Ordinary,Fintype.card_fin] using h

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.change
#print axioms SSM.OrderedWorkload.Conditional.bounds
