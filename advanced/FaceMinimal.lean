import FaceTests

/-! Exact row budgets for a partial table preserving every rational hidden
space of a count query. The objective concerns the entire family of spaces,
including faces with no new rows. -/
namespace SSM.FaceMinimal
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n m k : ℕ} {Y : Type}

/-- Coordinate projection, retaining the original alphabet as ambient space. -/
def cut (S : Face n) : Space n →ₗ[ℚ] Space n where
  toFun v j := if j ∈ S then v j else 0
  map_add' v w := by ext j; by_cases h : j ∈ S <;> simp [h]
  map_smul' c v := by ext j; by_cases h : j ∈ S <;> simp [h]

theorem cut_on (S : Face n) (v : Space n) : On S (cut S v) := by
  intro j hj
  simp [cut,hj]

theorem cut_of_on {S : Face n} {v : Space n} (h : On S v) : cut S v = v := by
  ext j
  by_cases hj : j ∈ S <;> simp [cut,hj]
  exact (h j hj).symm

theorem cut_cut {S T : Face n} (sub : S ⊆ T) (v : Space n) :
    cut T (cut S v) = cut S v :=
  cut_of_on (on_grow sub (cut_on S v))

variable (f : Counts n → Y)

/-- Face functionals extended by zero. Taking the preimage ensures that
annihilators cannot acquire extra coefficients outside the face. -/
def visible (S : Face n) : Submodule ℚ (Test n) :=
  ((hidden f S).comap (cut S)).dualAnnihilator

theorem visible_iff (S : Face n) (L : Test n) :
    L ∈ visible f S ↔ ∀ v, cut S v ∈ hidden f S → L v = 0 :=
  Submodule.mem_dualAnnihilator L

theorem supported {S : Face n} {L : Test n} (h : L ∈ visible f S) :
    (cut S).dualMap L = L := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.dualMap_apply,← sub_eq_zero,← map_sub]
  apply (visible_iff f S L).mp h
  rw [map_sub,cut_cut (Finset.Subset.refl S),sub_self]
  exact Submodule.zero_mem _

theorem restrict_le {S T : Face n} (h : S ⊆ T) :
    (visible f T).map (cut S).dualMap ≤ visible f S := by
  rintro _ ⟨L,hL,rfl⟩
  apply (visible_iff f S _).mpr
  intro v hv
  rw [LinearMap.dualMap_apply]
  apply (visible_iff f T L).mp hL
  rw [cut_cut h]
  exact hidden_mono f h hv

/-- The denominator in the face quotient, using all strict supersets. -/
def inherited (S : Face n) : Submodule ℚ (Test n) :=
  ⨆ T : Face n, ⨆ (_ : S ⊂ T), (visible f T).map (cut S).dualMap

theorem inherited_le (S : Face n) : inherited f S ≤ visible f S :=
  iSup_le fun _ => iSup_le fun h => restrict_le f h.1

theorem covers_suffice (S : Face n) :
    inherited f S =
      ⨆ j : Fin n, ⨆ (_ : j ∉ S), (visible f (insert j S)).map (cut S).dualMap := by
  apply le_antisymm
  · refine iSup_le fun T => iSup_le fun h => ?_
    obtain ⟨j,hj,hjs⟩ := Finset.exists_of_ssubset h
    refine le_iSup_of_le j (le_iSup_of_le hjs ?_)
    rintro _ ⟨L,hL,rfl⟩
    have sub : insert j S ⊆ T := Finset.insert_subset hj h.1
    refine ⟨(cut (insert j S)).dualMap L,restrict_le f sub ⟨L,hL,rfl⟩,?_⟩
    apply LinearMap.ext
    intro v
    simp only [LinearMap.dualMap_apply,cut_cut (Finset.subset_insert j S)]
  · refine iSup_le fun j => iSup_le fun h => ?_
    exact le_iSup_of_le (insert j S) (le_iSup_of_le (Finset.ssubset_insert h) le_rfl)

/-- Number of genuinely new independent tests needed at this face. -/
def need (S : Face n) : ℕ :=
  Module.finrank ℚ ((visible f S) ⧸ (inherited f S).submoduleOf (visible f S))

theorem dim_split (S : Face n) :
    need f S + Module.finrank ℚ (inherited f S) = Module.finrank ℚ (visible f S) := by
  have h := ((inherited f S).submoduleOf (visible f S)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (inherited_le f S)).finrank_eq] at h
  exact h


variable (P : Table m n)

/-- Rows counted by the exact domain of specified entries. This counts
specified zeros as entries and counts duplicate rows with multiplicity. -/
abbrev AtDomain (S : Face n) := {i : Fin m // domain P i = S}

def exactRows (S : Face n) : Submodule ℚ (Test n) :=
  Submodule.span ℚ (Set.range fun i : AtDomain P S => (cut S).dualMap (score P i))

theorem row_visible (i : Fin m) :
    (cut (domain P i)).dualMap (score P i) ∈ visible (readTable P) (domain P i) := by
  apply (visible_iff _ _ _).mpr
  intro v hv
  exact ((table_spec P) _ _ (cut_on _ v)).mp hv i (Finset.Subset.refl _)

/-- The contribution at a face splits into the inherited tests and the
span of rows with precisely this domain. The sum may overlap. -/
theorem table_split (S : Face n) :
    inherited (readTable P) S ⊔ exactRows P S = visible (readTable P) S := by
  apply le_antisymm
  · refine sup_le (inherited_le _ _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    subst S
    exact row_visible P i
  · let U := inherited (readTable P) S ⊔ exactRows P S
    change visible (readTable P) S ≤ U
    have co : U.dualCoannihilator ≤ (hidden (readTable P) S).comap (cut S) := by
      intro v hv
      apply ((table_spec P) S _ (cut_on S v)).mpr
      intro i sub
      apply (Submodule.mem_dualCoannihilator v).mp hv ((cut S).dualMap (score P i))
      by_cases e : domain P i = S
      · exact (le_sup_right : exactRows P S ≤ U)
          (Submodule.subset_span ⟨⟨i,e⟩,rfl⟩)
      · have h : S ⊂ domain P i :=
          Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm e⟩
        apply (le_sup_left : inherited (readTable P) S ≤ U)
        have le : (visible (readTable P) (domain P i)).map (cut S).dualMap ≤
            inherited (readTable P) S :=
          le_iSup_of_le (domain P i) (le_iSup_of_le h le_rfl)
        apply le
        refine ⟨_,row_visible P i,?_⟩
        apply LinearMap.ext
        intro w
        simp only [LinearMap.dualMap_apply,cut_cut sub]
    have h : visible (readTable P) S ≤ U.dualCoannihilator.dualAnnihilator := by
      intro L hL
      exact (Submodule.mem_dualAnnihilator _).mpr fun v hv =>
        (visible_iff _ _ _).mp hL v (co hv)
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at h

/-- The actual semantics of a partial table, for all support faces. -/
def Preserves : Prop := ∀ S, hidden (readTable P) S = hidden f S

theorem visible_eq_iff (S : Face n) :
    visible (readTable P) S = visible f S ↔ hidden (readTable P) S = hidden f S := by
  constructor
  · intro h
    have e := congrArg (fun U : Submodule ℚ (Test n) => U.dualCoannihilator) h
    simp only [visible,Subspace.dualAnnihilator_dualCoannihilator_eq] at e
    apply Submodule.ext
    intro v
    constructor
    · intro hv
      have hc : v ∈ (hidden (readTable P) S).comap (cut S) := by
        rw [Submodule.mem_comap,cut_of_on (hidden_on _ hv)]
        exact hv
      rwa [e,Submodule.mem_comap,cut_of_on (hidden_on _ hv)] at hc
    · intro hv
      have hc : v ∈ (hidden f S).comap (cut S) := by
        rw [Submodule.mem_comap,cut_of_on (hidden_on _ hv)]
        exact hv
      rwa [← e,Submodule.mem_comap,cut_of_on (hidden_on _ hv)] at hc
  · intro h
    rw [visible,visible,h]

theorem preserves_iff :
    Preserves f P ↔ ∀ S, inherited f S ⊔ exactRows P S = visible f S := by
  constructor
  · intro h S
    have e (T : Face n) := (visible_eq_iff f P T).mpr (h T)
    have hi : inherited (readTable P) S = inherited f S := by simp only [inherited,e]
    rw [← hi,table_split,e]
  · intro h S
    apply (visible_eq_iff f P S).mp
    refine Finset.strongDownwardInductionOn S ?_ (Finset.card_le_univ S)
    intro T ih _
    have hi : inherited (readTable P) T = inherited f T := by
      unfold inherited
      apply iSup_congr
      intro U
      apply iSup_congr
      intro sub
      rw [ih (Finset.card_le_univ U) sub]
    rw [← table_split,hi,h]

theorem face_bound (h : Preserves f P) (S : Face n) :
    need f S ≤ Fintype.card (AtDomain P S) := by
  have b : Module.finrank ℚ (exactRows P S) ≤ Fintype.card (AtDomain P S) :=
    finrank_range_le_card (R := ℚ) (fun i : AtDomain P S => (cut S).dualMap (score P i))
  have d := (inherited f S).finrank_sup_add_finrank_inf_eq (exactRows P S)
  rw [(preserves_iff f P).mp h S,← dim_split f S] at d
  omega

theorem total_bound (h : Preserves f P) : ∑ S, need f S ≤ m := by
  have e : ∑ S, Fintype.card (AtDomain P S) = m := by
    simpa [AtDomain] using Fintype.sum_fiberwise (domain P) (fun _ => 1 : Fin m → ℕ)
  exact (Finset.sum_le_sum fun S _ => face_bound f P h S).trans e.le


/-- Choose a basis of a complement inside the visible space. -/
theorem complement_basis (S : Face n) :
    ∃ L : Fin (need f S) → Test n,
      inherited f S ⊔ Submodule.span ℚ (Set.range L) = visible f S ∧
      inherited f S ⊓ Submodule.span ℚ (Set.range L) = ⊥ := by
  obtain ⟨C,hC⟩ := (inherited f S).exists_isCompl
  let U := C ⊓ visible f S
  have hu : inherited f S ⊔ U = visible f S := by
    rw [show U = _ from rfl,← sup_inf_assoc_of_le C (inherited_le f S),
      hC.sup_eq_top,top_inf_eq]
  have hi : inherited f S ⊓ U = ⊥ := by
    simp only [U,← inf_assoc,hC.inf_eq_bot,bot_inf_eq]
  have hd : need f S = Module.finrank ℚ U := by
    have d := (inherited f S).finrank_sup_add_finrank_inf_eq U
    rw [hu,hi,← dim_split f S] at d
    simp only [finrank_bot,add_zero] at d
    omega
  rw [hd]
  let b := Module.finBasis ℚ U
  refine ⟨U.subtype ∘ b,?_⟩
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
  exact ⟨hu,hi⟩

def fresh (S : Face n) : Fin (need f S) → Test n := (complement_basis f S).choose

theorem fresh_span (S : Face n) :
    inherited f S ⊔ Submodule.span ℚ (Set.range (fresh f S)) = visible f S :=
  (complement_basis f S).choose_spec.1

theorem fresh_mem (S : Face n) (i : Fin (need f S)) : fresh f S i ∈ visible f S := by
  rw [← fresh_span]
  exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,_,Submodule.subset_span ⟨i,rfl⟩,zero_add _⟩

abbrev budget := ∑ S, need f S

def index : (Σ S, Fin (need f S)) ≃ Fin (budget f) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,budget])

/-- A table over the unchanged alphabet, with one row per fresh basis
element. Every coordinate in its face is specified, including all zeros. -/
def small : Table (budget f) n := fun i j =>
  let p := (index f).symm i
  if j ∈ p.1 then some (fresh f p.1 p.2 (Pi.basisFun ℚ (Fin n) j)) else none

theorem small_domain (S : Face n) (i : Fin (need f S)) :
    domain (small f) (index f ⟨S,i⟩) = S := by
  ext j
  by_cases hj : j ∈ S <;> simp [in_domain,small,hj]

theorem small_score (S : Face n) (i : Fin (need f S)) :
    (cut S).dualMap (score (small f) (index f ⟨S,i⟩)) = fresh f S i := by
  apply LinearMap.ext
  intro v
  let L := fresh f S i
  let b := Pi.basisFun ℚ (Fin n)
  have e : L (cut S v) = L v :=
    DFunLike.congr_fun (supported f (fresh_mem f S i)) v
  change (∑ j, ((small f (index f ⟨S,i⟩) j).getD 0) * cut S v j) = L v
  rw [← e]
  conv_rhs => rw [← b.sum_repr (cut S v),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold small
  rw [Equiv.symm_apply_apply]
  by_cases hj : j ∈ S <;> simp [b,L,cut,hj,mul_comm]

theorem small_rows (S : Face n) :
    exactRows (small f) S = Submodule.span ℚ (Set.range (fresh f S)) := by
  unfold exactRows
  congr 1
  ext L
  constructor
  · rintro ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨⟨T,j⟩,rfl⟩ := (index f).surjective i
    rw [small_domain] at hi
    subst hi
    exact ⟨j,(small_score f T j).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨index f ⟨S,i⟩,small_domain f S i⟩,small_score f S i⟩

theorem small_preserves : Preserves f (small f) := by
  apply (preserves_iff _ _).mpr
  intro S
  rw [small_rows,fresh_span]

/-- Equality of total row counts forces simultaneous equality on all faces. -/
theorem optimal_iff (h : Preserves f P) :
    m = budget f ↔ ∀ S, Fintype.card (AtDomain P S) = need f S := by
  have e : ∑ S, Fintype.card (AtDomain P S) = m := by
    simpa [AtDomain] using Fintype.sum_fiberwise (domain P) (fun _ => 1 : Fin m → ℕ)
  have d := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun S _ => face_bound f P h S)
  rw [e] at d
  simpa only [Finset.mem_univ,forall_true_left,eq_comm,budget] using d

theorem small_count (S : Face n) :
    Fintype.card (AtDomain (small f) S) = need f S :=
  (optimal_iff f _ (small_preserves f)).mp rfl S

theorem exact_minimum :
    IsLeast {m : ℕ | ∃ P : Table m n, ∀ S, hidden (readTable P) S = hidden f S}
      (∑ S, need f S) := by
  refine ⟨⟨small f,small_preserves f⟩,?_⟩
  rintro m ⟨P,h⟩
  exact total_bound f P h


/-- The same rational counter map works online, with finite control allowed. -/
theorem online_equiv (h : Preserves f P) (A : Counter n k) :
    Online f A ↔ Online (readTable P) A := by
  simp only [online_iff,Admissible,h _]

theorem width_equiv (h : Preserves f P) (k : ℕ) :
    (∃ A : Counter n k, Online f A) ↔ CompletionRankLE P k := by
  rw [← table_width]
  exact exists_congr (online_equiv f P h)

open SSM.Adaptive

theorem rank_equiv (h : Preserves f P) (S : Face n) :
    (block P S).rank = (block (compile f) S).rank := by
  let A := (block P S).mulVecLin
  let B := (block (compile f) S).mulVecLin
  have e : LinearMap.ker A = LinearMap.ker B := by
    ext v
    simp only [A,B,LinearMap.mem_ker,block_eq_hidden,compile_hidden,h _]
  have a := A.finrank_range_add_finrank_ker
  rw [e] at a
  exact Nat.add_right_cancel (a.trans B.finrank_range_add_finrank_ker.symm)

theorem degree_equiv (h : Preserves f P) : q P = degree f := by
  simp only [degree,q,rank_equiv f P h]

/-- Reuse the original query's sound label policy with this table, including
when it has no rows. The old packStep transition and its bound apply verbatim. -/
theorem packed_readout (h : Preserves f P) (p : Policy) (hp : SoundPolicy f p) :
    ∃ d : Packed p m n → Y, ∀ w : Word n,
      d (w.foldl (packStep P p) (packed P p 0)) = f (hist w) := by
  have read : ∃ d : Packed p m n → Y, ∀ x, d (packed P p x) = f x := by
    apply decoder _ _
    intro x y eq
    obtain ⟨hl,he⟩ := Prod.mk.inj eq
    have hy : On (large p x) (tailCounts p y) := by rw [large_eq hl]; exact tail_on _ _
    have diff : vec (tailCounts p x) - vec (tailCounts p y) ∈ hidden f (large p x) := by
      rw [← h _]
      exact Submodule.subset_span ⟨_,_,tail_on p x,hy,table_future P he,rfl⟩
    rw [tail_delta hl] at diff
    simpa using hp x y hl diff 0
  obtain ⟨d,hd⟩ := read
  exact ⟨d,fun w => by rw [pack_fold,hd]⟩

end
end SSM.FaceMinimal
#print axioms SSM.FaceMinimal.covers_suffice
#print axioms SSM.FaceMinimal.preserves_iff
#print axioms SSM.FaceMinimal.face_bound
#print axioms SSM.FaceMinimal.small_preserves
#print axioms SSM.FaceMinimal.small_count
#print axioms SSM.FaceMinimal.exact_minimum
#print axioms SSM.FaceMinimal.online_equiv
#print axioms SSM.FaceMinimal.width_equiv
#print axioms SSM.FaceMinimal.degree_equiv
#print axioms SSM.FaceMinimal.packed_readout
