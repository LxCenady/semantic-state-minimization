import MapFamilies

/-! Exact finite description of all hidden families in one fixed-map class.
On a stable face the space is fixed. On each remaining face, select one
coordinate that must vanish. The constraints restrict down to all subfaces.
Choices on different faces need not agree. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

abbrev Pins (n : ℕ) := Face n → Face n

variable (f : Counts n → Y) (g : Counts n → Z)

theorem stable_same (h : Same f g) (S : Face n) :
    prune f S = S ↔ prune g S = S := by
  simp only [stable_iff,(same_good f g).mp h]

theorem stable_hidden (h : Same f g) (S : Face n) (hs : prune f S = S) :
    hidden f S = hidden g S := by
  have fix {X : Type} (q : Counts n → X) (e : prune q S = S) : core q S = S :=
    Finset.Subset.antisymm (core_sub q S) (greatest q e (Finset.Subset.refl _))
  have t := (same_maps f g).mp h S
  rwa [envelope,envelope,fix f hs,fix g ((stable_same f g h S).mp hs)] at t

def Valid (p : Pins n) : Prop := ∀ S,
  if prune f S = S then p S = ∅
  else ∃ i ∈ S, i ∉ core f S ∧ p S = {i}

def Allowed (p : Pins n) (S : Face n) (v : Space n) : Prop :=
  if prune f S = S then v ∈ hidden f S else ∀ i ∈ p S, v i = 0

theorem allow_good {p : Pins n} (ok : Valid f p) {v : Space n}
    (hv : Good f v) {S : Face n} (sub : support v ⊆ S) : Allowed f p S v := by
  unfold Allowed
  split
  · exact hidden_mono f sub hv
  · next e =>
      have u := ok S
      rw [if_neg e] at u
      obtain ⟨i,_,hi,eq⟩ := u
      simp only [eq,Finset.mem_singleton,forall_eq]
      exact by_contra fun ne => hi (greatest f (prune_support f hv) sub (mem_support.mpr ne))

theorem allowed_self {p : Pins n} (ok : Valid f p) {v : Space n}
    (a : Allowed f p (support v) v) : Good f v := by
  unfold Allowed at a
  split at a
  · exact a
  · next e =>
      have u := ok (support v)
      rw [if_neg e] at u
      obtain ⟨i,hi,_,eq⟩ := u
      exact False.elim (mem_support.mp hi (a i (by simp [eq])))

variable (p : Pins n)

def ceiling (S : Face n) : Submodule ℚ (Space n) where
  carrier := {v | On S v ∧ ∀ T, S ⊆ T → Allowed f p T v}
  zero_mem' := by
    refine ⟨fun i _ => rfl,fun T _ => ?_⟩
    unfold Allowed
    split
    · exact zero_mem _
    · exact fun _ _ => rfl
  add_mem' := by
    rintro u v ⟨hu,a⟩ ⟨hv,b⟩
    refine ⟨fun i hi => by simp [hu i hi,hv i hi],fun T le => ?_⟩
    specialize a T le
    specialize b T le
    unfold Allowed at *
    by_cases e : prune f T = T <;> simp only [e,↓reduceIte] at *
    · exact Submodule.add_mem _ a b
    · exact fun i hi => by simp [a i hi,b i hi]
  smul_mem' := by
    rintro c u ⟨hu,a⟩
    refine ⟨fun i hi => by simp [hu i hi],fun T le => ?_⟩
    specialize a T le
    unfold Allowed at *
    by_cases e : prune f T = T <;> simp only [e,↓reduceIte] at *
    · exact Submodule.smul_mem _ _ a
    · exact fun i hi => by simp [a i hi]

theorem ceiling_regular : Regular (ceiling f p) :=
  ⟨fun _ _ st _ h => ⟨on_grow st h.1,fun U su => h.2 U (st.trans su)⟩,fun _ _ h => h.1⟩

theorem envelope_ceiling (ok : Valid f p) : envelope f ≤ ceiling f p := by
  intro S
  rw [← span_good]
  apply Submodule.span_le.mpr
  exact fun v hv => ⟨hv.1,fun _ le => allow_good f ok hv.2 ((on_support.mp hv.1).trans le)⟩

theorem pick_pin (eq : Same f g) (S : Face n) :
    ∃ X : Face n,
      (if prune f S = S then X = ∅ else ∃ i ∈ S, i ∉ core f S ∧ X = {i}) ∧
      ∀ v ∈ hidden g S, (if prune f S = S then v ∈ hidden f S else ∀ i ∈ X, v i = 0) := by
  by_cases h : prune f S = S
  · exact ⟨∅,by simp only [if_pos h,stable_hidden f g eq S h]; simp⟩
  · have ne := mt (stable_same f g eq S).mpr h
    obtain ⟨i,hi,no⟩ := Finset.exists_of_ssubset
      (show prune g S ⊂ S from ⟨prune_sub g S,fun t =>
        ne (Finset.Subset.antisymm (prune_sub g S) t)⟩)
    have nz (v) (hv : v ∈ hidden g S) : v i = 0 :=
      by_contra fun e => no (Finset.mem_filter.mpr ⟨hi,v,hv,e⟩)
    have nc : i ∉ core f S := by
      intro hx
      obtain ⟨v,good,he⟩ := (stable_iff f _).mp (stable f S)
      have a : i ∈ support v := he.symm ▸ hx
      have b := (same_good f g).mp eq v |>.mp good
      exact mem_support.mp a (nz v (hidden_mono g (he.symm ▸ core_sub f S) b))
    refine ⟨{i},by rw [if_neg h]; exact ⟨i,hi,nc,rfl⟩,?_⟩
    exact fun v hv => by simpa [h] using nz v hv

theorem bounded_by_pins (eq : Same f g) :
    ∃ p : Pins n, Valid f p ∧ hidden g ≤ ceiling f p := by
  choose pins spec using pick_pin f g eq
  refine ⟨pins,fun S => (spec S).1,?_⟩
  exact fun _ v h => ⟨hidden_on g h,fun T sub => (spec T).2 v (hidden_mono g sub h)⟩

theorem classification :
    Same f g ↔ envelope f ≤ hidden g ∧ ∃ p : Pins n, Valid f p ∧ hidden g ≤ ceiling f p := by
  constructor
  · intro e
    exact ⟨fun S => ((same_maps f g).mp e S).le.trans (envelope_le g S),bounded_by_pins f g e⟩
  · rintro ⟨lo,p,hp,hi⟩
    apply (same_good f g).mpr
    intro v
    constructor
    · intro h
      apply lo (support v)
      rw [← span_good]
      exact Submodule.subset_span ⟨on_support.mpr (Finset.Subset.refl _),h⟩
    · exact fun h => allowed_self f hp ((hi _ h).2 _ (Finset.Subset.refl _))

theorem exact_families (H : Family n) :
    (∃ (X : Type) (q : Counts n → X), Same f q ∧ hidden q = H) ↔
      Regular H ∧ envelope f ≤ H ∧ ∃ p : Pins n, Valid f p ∧ H ≤ ceiling f p := by
  constructor
  · rintro ⟨_,q,h,rfl⟩
    exact ⟨hidden_regular q,(classification f q).mp h⟩
  · rintro ⟨reg,h⟩
    have eq := realize_hidden H reg
    exact ⟨_,realize H,(classification _ _).mpr (by rw [eq]; exact h),eq⟩

end
end SSM.MapCore

#print axioms SSM.MapCore.exact_families
