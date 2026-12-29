import MapCappedDesign

/-! Rigidity at equality. A single row on a k-face must force a
coordinate to vanish, since otherwise the rational kernel would have
a vector with exactly that support. -/
namespace SSM.MapCapped
noncomputable section
open scoped Classical
open Finset SSM.Semantic SSM.FixedMatrix SSM.FaceTests SSM.FaceAntichain SSM.MapCore
variable {n k m : ℕ} {P : Table m n}

theorem forced_coordinate (h : Same k P) (pos : 0 < k) (S : ↥(layer n k)) :
    ∃ i ∈ S.val, ∀ v ∈ hidden (readTable P) S.val, v i = 0 := by
  by_contra bad
  push_neg at bad
  have stable : prune (readTable P) S.val = S.val := by
    apply Subset.antisymm (prune_sub _ _)
    exact fun i hi => mem_filter.mpr ⟨hi,bad i hi⟩
  obtain ⟨v,ok,sv⟩ := (stable_iff _ _).mp stable
  have card := (in_layer _).mp S.property
  have eq := (same_iff.mp h v).mp ok
  rw [sv,card] at eq
  rw [eq.resolve_right (lt_irrefl _),support_zero] at sv
  rw [← sv,card_empty] at card
  omega

theorem coordinate_only {S : Face n} (i : Fin n) (hi : i ∈ S) (L : Test n)
    (forced : ∀ v, On S v → L v = 0 → v i = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ v, On S v → L v = c*v i := by
  let u : Space n := Pi.single i 1
  have hu : On S u := by
    intro j hj
    have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    exact Pi.single_eq_of_ne ne _
  have unit : u i = 1 := Pi.single_eq_same _ _
  refine ⟨L u,fun z => one_ne_zero (unit.symm.trans (forced _ hu z)),?_⟩
  intro v hv
  have on : On S (L u • v - L v • u) := by
    intro j hj
    simp [hv j hj,hu j hj]
  have annihilate : L (L u • v - L v • u) = 0 := by
    simp [mul_comm]
  have e := forced _ on annihilate
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit,mul_one] at e
  exact (sub_eq_zero.mp e).symm

theorem tight_index (h : Same k P) (pos : 0 < k) (tight : m = n.choose k) :
    ∃ e : ↥(layer n k) ≃ Fin m, ∀ S, domain P (e S) = S.val := by
  obtain ⟨f,inj,hf⟩ := embedding h pos
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj,by rw [layer_card,Fintype.card_fin,tight]⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

variable (e : ↥(layer n k) ≃ Fin m) (dom : ∀ S, domain P (e S) = S.val)

include dom in
theorem one_test (S : ↥(layer n k)) (v : Space n) (on : On S.val v) :
    v ∈ hidden (readTable P) S.val ↔ score P (e S) v = 0 := by
  rw [table_spec P _ _ on]
  constructor
  · exact fun all => all _ (dom S).ge
  · intro hz r sub
    obtain ⟨T,rfl⟩ := e.surjective r
    rw [dom] at sub
    have eq : S = T := Subtype.ext (eq_of_subset_of_card_le sub
      (by rw [(in_layer _).mp S.property,(in_layer _).mp T.property]))
    rwa [← eq]

include dom in
theorem normal (h : Same k P) (pos : 0 < k) : NormalForm k P := by
  choose p hp forced using forced_coordinate h pos
  have only (S : ↥(layer n k)) : ∃ c : ℚ, c ≠ 0 ∧
      ∀ v, On S.val v → score P (e S) v = c*v (p S) :=
    coordinate_only _ (hp S) _ (fun v on eq => forced S v ((one_test e dom S v on).mpr eq))
  choose c nz value using only
  have eq : P = design e p c := by
    funext r j
    obtain ⟨S,rfl⟩ := e.surjective r
    have mem : j ∈ S.val ↔ (P (e S) j).isSome := by rw [← dom S,in_domain]
    by_cases hj : j ∈ S.val
    · have on : On S.val (Pi.single j (1:ℚ)) := by
        intro l hl
        have ne : l ≠ j := fun h => hl (h.symm ▸ hj)
        exact Pi.single_eq_of_ne ne _
      have coeff := value S _ on
      rw [score,form_basis,row] at coeff
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (mem.mp hj)
      by_cases g : j = p S
      · subst j
        simp [hx] at coeff
        simp [design,hj,hx,coeff]
      · simp [hx,Pi.single_eq_of_ne (Ne.symm g)] at coeff
        simp [design,hj,hx,coeff,g]
    · have absent : P (e S) j = none := Option.not_isSome_iff_eq_none.mp (mt mem.mpr hj)
      simp [design,hj,absent]
  refine ⟨e,p,c,⟨hp,?_⟩,nz,eq⟩
  intro T ne le
  have bad : ¬ Good (readTable P) (ones T) := by
    rw [same_iff.mp h,support_ones]
    rintro (zero|lt)
    · exact ne.ne_empty ((support_ones T).symm.trans
        ((congrArg support zero).trans support_zero))
    · exact not_lt.mpr le lt
  rw [Good,support_ones] at bad
  have on := on_support.mpr (support_ones T).le
  have reject := mt ((table_spec P) _ _ on).mpr bad
  push_neg at reject
  obtain ⟨r,sub,ne⟩ := reject
  obtain ⟨S,rfl⟩ := e.surjective r
  rw [dom] at sub
  refine ⟨S,sub,?_⟩
  apply Classical.byContradiction
  intro miss
  apply ne
  rw [value S _ (on_grow sub on)]
  simp [ones,miss]

theorem optimal_iff (pos : 0 < k) :
    (Same k P ∧ m = n.choose k) ↔ NormalForm k P := by
  constructor
  · rintro ⟨h,tight⟩
    obtain ⟨e,dom⟩ := tight_index h pos tight
    exact normal e dom h pos
  · rintro ⟨e,p,c,hit,nz,rfl⟩
    refine ⟨hits_suffice e p c hit nz,?_⟩
    simpa only [layer_card,Fintype.card_fin] using (Fintype.card_congr e).symm

end
end SSM.MapCapped
#print axioms SSM.MapCapped.optimal_iff
