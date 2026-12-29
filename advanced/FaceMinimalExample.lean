import FaceMinimal

/-! A quadratic gap between the row counts for all face kernels and for
all feasible maps. Both optima are over tables on the original alphabet. -/
namespace SSM.FaceMinimalExample
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests SSM.FaceMinimal
variable {n m k : ℕ} (r : Fin n)

/-- Before all letters appear return the full vector, then keep one count.
The two outputs carry different tags. -/
def query (x : Counts n) : Counts n ⊕ ℕ :=
  if ∀ j, x j ≠ 0 then .inr (x r) else .inl x

theorem proper {S : Face n} (h : S ≠ Finset.univ) : hidden (query r) S = ⊥ := by
  apply (distinguished_iff _ _).mp
  intro x y hx hy hf
  obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr h)
  have nx : ¬∀ i, x i ≠ 0 := fun g => g j (hx j hj)
  have ny : ¬∀ i, y i ≠ 0 := fun g => g j (hy j hj)
  simpa only [add_zero,query,if_neg nx,if_neg ny,Sum.inl.injEq] using hf 0

theorem full (v : Space n) : v ∈ hidden (query r) Finset.univ ↔ v r = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨x,y,_,_,e,rfl⟩ := hd
      let u : Counts n := fun _ => 1
      have pos (a : Counts n) : ∀ i, (a + u) i ≠ 0 := by simp [u]
      have eq : x r = y r := by
        have h := e u
        rw [query,query,if_pos (pos x),if_pos (pos y),Sum.inr.injEq] at h
        simpa only [Pi.add_apply,add_left_inj] using h
      simp [vec,eq]
    | zero => rfl
    | add _ _ _ _ h g => simp [h,g]
    | smul _ _ _ h => simp [h]
  · intro hv
    have onAll (x : Counts n) : On Finset.univ x := by simp [On]
    obtain ⟨b,x,y,hb,_,_,e⟩ := rational_difference Finset.univ v (by simp [On])
    have hr : x r = y r := by
      have h := congrFun e r
      simp only [Pi.smul_apply,hv,smul_zero,Pi.sub_apply,vec,eq_comm (a := (0:ℚ)),
        sub_eq_zero,Nat.cast_inj] at h
      exact h
    let u : Counts n := fun _ => 1
    have eq : Future (query r) (x+u) (y+u) := by
      intro z
      have pos (a : Counts n) : ∀ i, (a+u+z) i ≠ 0 := by simp [u]
      rw [query,query,if_pos (pos x),if_pos (pos y)]
      simp only [Pi.add_apply,hr]
    apply ((hidden _ _).smul_mem_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
    exact Submodule.subset_span ⟨x+u,y+u,onAll _,onAll _,eq,
      by rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]⟩

/-- Although the full face hides a hyperplane, every kernel vector of
a feasible map must then lie on the proper face omitting r. -/
theorem online_iff_injective (A : Counter n k) :
    Online (query r) A ↔ Function.Injective A := by
  rw [online_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h v hv
    have hr := (full r v).mp (h Finset.univ v (by simp [On]) hv)
    let S := Finset.univ.erase r
    have onS : On S v := by
      intro j hj
      have : j = r := by simpa [S] using hj
      rwa [this]
    have mem := h S v onS hv
    rw [proper r (Finset.ssubset_univ_iff.mp (Finset.erase_ssubset (Finset.mem_univ r))),
      Submodule.mem_bot] at mem
    exact mem
  · intro inj S v _ hv
    rw [inj v hv]
    exact Submodule.zero_mem _

def identityTable (n : ℕ) : Table n n := fun i j => some (if i = j then 1 else 0)

theorem identity_iff (A : Counter n k) :
    Online (readTable (identityTable n)) A ↔ Function.Injective A := by
  rw [online_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h v hv
    have hall : On Finset.univ v := by simp [On]
    funext i
    have hi : Finset.univ ⊆ domain (identityTable n) i := by
      intro j _
      simp [in_domain,identityTable]
    have e := ((table_spec _) _ v hall).mp (h _ v hall hv) i hi
    change ∑ j, ((identityTable n i j).getD 0) * v j = 0 at e
    simpa [identityTable,ite_mul] using e
  · intro inj S v _ hv
    rw [inj v hv]
    exact Submodule.zero_mem _

/-- Zero-fill each row. Its total reveals the score whenever that row is active. -/
theorem row_map (P : Table m n) :
    Online (readTable P) (LinearMap.pi (score P) : Counter n m) := by
  apply (online_iff _ _).mpr
  intro S v hv h
  exact ((table_spec P) _ _ hv).mpr fun i _ => congrFun h i

def SameMaps (P : Table m n) : Prop :=
  ∀ k, ∀ A : Counter n k, Online (query r) A ↔ Online (readTable P) A

theorem identity_same : SameMaps r (identityTable n) := by
  intro k A
  rw [online_iff_injective,identity_iff]

theorem map_minimum : IsLeast {m | ∃ P : Table m n, SameMaps r P} n := by
  refine ⟨⟨identityTable n,identity_same r⟩,?_⟩
  rintro m ⟨P,hP⟩
  have inj := (online_iff_injective r _).mp ((hP _ _).mpr (row_map P))
  simpa [Space,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj


theorem visible_proper {S : Face n} (h : S ≠ Finset.univ) :
    Module.finrank ℚ (visible (query r) S) = S.card := by
  let a : Space n →ₗ[ℚ] (S → ℚ) := LinearMap.pi fun i => LinearMap.proj i.val
  have onto : LinearMap.range a = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨fun i => if hi : i ∈ S then y ⟨i,hi⟩ else 0,?_⟩
    funext i
    simp [a,i.property]
  have ker : (hidden (query r) S).comap (cut S) = LinearMap.ker a := by
    rw [proper r h]
    ext v
    rw [Submodule.mem_comap,Submodule.mem_bot,LinearMap.mem_ker]
    constructor
    · intro e
      funext i
      simpa [cut,i.property,a] using congrFun e i.val
    · intro e
      funext i
      by_cases hi : i ∈ S
      · simpa [cut,hi,a] using congrFun e ⟨i,hi⟩
      · simp [cut,hi]
  rw [visible,ker]
  have e := a.finrank_range_add_finrank_ker
  rw [onto,finrank_top,Module.finrank_pi,Fintype.card_coe] at e
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker a)
  exact Nat.add_left_cancel ((d.trans e.symm).trans (Nat.add_comm _ _))

theorem full_test (L : Test n) :
    L ∈ visible (query r) Finset.univ ↔ ∀ v : Space n, v r = 0 → L v = 0 := by
  simp [visible_iff,full,cut]

theorem visible_full : Module.finrank ℚ (visible (query r) Finset.univ) = 1 := by
  let a : Test n := LinearMap.proj r
  have onto : LinearMap.range a = ⊤ := by
    exact LinearMap.range_eq_top.mpr fun y => ⟨fun _ => y,rfl⟩
  have ker : visible (query r) Finset.univ = (LinearMap.ker a).dualAnnihilator := by
    ext L
    rw [full_test,Submodule.mem_dualAnnihilator]
    rfl
  rw [ker]
  have e := a.finrank_range_add_finrank_ker
  rw [onto,finrank_top,Module.finrank_self] at e
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker a)
  exact Nat.add_left_cancel ((d.trans e.symm).trans (Nat.add_comm _ _))

theorem need_full : need (query r) Finset.univ = 1 := by
  have h : inherited (query r) Finset.univ = ⊥ := by simp [covers_suffice]
  have d := dim_split (query r) Finset.univ
  rw [h,finrank_bot,add_zero,visible_full] at d
  exact d

abbrev facet (i : Fin n) : Face n := Finset.univ.erase i

theorem from_full (i : Fin n) :
    inherited (query r) (facet i) =
      (visible (query r) Finset.univ).map (cut (facet i)).dualMap := by
  have h : facet i ⊂ Finset.univ := Finset.erase_ssubset (Finset.mem_univ i)
  apply le_antisymm
  · refine iSup_le fun T => iSup_le fun hT => ?_
    obtain ⟨j,hj,hji⟩ := Finset.exists_of_ssubset hT
    have ji : j = i := by simpa [facet] using hji
    have all : T = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro a
      by_cases ha : a = i
      · rwa [ha,← ji]
      · exact hT.1 (by simp [facet,ha])
    rw [all]
  · exact le_iSup_of_le Finset.univ (le_iSup_of_le h le_rfl)

theorem inherited_facet (i : Fin n) :
    Module.finrank ℚ (inherited (query r) (facet i)) = if i = r then 0 else 1 := by
  rw [from_full]
  by_cases e : i = r
  · rw [if_pos e,Submodule.finrank_eq_zero]
    apply bot_unique
    rintro _ ⟨L,hL,rfl⟩
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro v
    exact (full_test r L).mp hL _ (by simp [cut,facet,e])
  · have eq (L : Test n) (hL : L ∈ visible (query r) Finset.univ) :
        (cut (facet i)).dualMap L = L := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.dualMap_apply,← sub_eq_zero,← map_sub]
      exact (full_test r L).mp hL _ (by simp [cut,facet,Ne.symm e])
    have same : (visible (query r) Finset.univ).map (cut (facet i)).dualMap =
        visible (query r) Finset.univ := by
      apply le_antisymm
      · rintro _ ⟨L,hL,rfl⟩
        rwa [eq L hL]
      · exact fun L hL => ⟨L,hL,eq L hL⟩
    rw [same,visible_full,if_neg e]

theorem need_facet (i : Fin n) :
    need (query r) (facet i) + (if i = r then 0 else 1) = n - 1 := by
  have d := dim_split (query r) (facet i)
  have h : facet i ≠ Finset.univ :=
    Finset.ssubset_univ_iff.mp (Finset.erase_ssubset (Finset.mem_univ _))
  rw [visible_proper r h,inherited_facet] at d
  simpa [facet] using d


theorem need_lower {S : Face n} (h : S ≠ Finset.univ) (other : ∀ i, S ≠ facet i) :
    need (query r) S = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr h)
  have sub : S ⊂ facet i := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _,hi⟩,other i⟩
  have hp : facet i ≠ Finset.univ :=
    Finset.ssubset_univ_iff.mp (Finset.erase_ssubset (Finset.mem_univ _))
  have eq : inherited (query r) S = visible (query r) S := by
    apply le_antisymm (inherited_le _ _)
    intro L hL
    have le : (visible (query r) (facet i)).map (cut S).dualMap ≤ inherited (query r) S :=
      le_iSup_of_le (facet i) (le_iSup_of_le sub le_rfl)
    apply le
    refine ⟨L,?_,supported _ hL⟩
    apply (visible_iff _ _ _).mpr
    intro v hv
    rw [proper r hp,Submodule.mem_bot] at hv
    have hz : cut S v = 0 := by
      funext j
      by_cases hj : j ∈ S
      · simpa only [cut,LinearMap.coe_mk,AddHom.coe_mk,if_pos hj,if_pos (sub.1 hj),
          Pi.zero_apply] using congrFun hv j
      · simp [cut,hj]
    apply (visible_iff _ _ _).mp hL
    rw [hz]
    exact Submodule.zero_mem _
  have d := dim_split (query r) S
  rw [eq] at d
  exact Nat.add_right_cancel (d.trans (Nat.zero_add _).symm)

theorem facets_sum :
    (∑ i, need (query r) (facet i)) = (n-1)^2 := by
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => need_facet r i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at d
  have e : (∑ i : Fin n, if i = r then 0 else 1 : ℕ) = n-1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    have h : (∑ i ∈ Finset.univ.erase r, if i = r then 0 else 1 : ℕ) =
        ∑ _ ∈ Finset.univ.erase r, (1 : ℕ) :=
      Finset.sum_congr rfl fun _ hi => if_neg (Finset.mem_erase.mp hi).1
    rw [h]
    simp
  rw [e] at d
  have hn : n = n-1+1 := by have := r.isLt; omega
  have ar : n * (n-1) = (n-1)^2 + (n-1) := by
    calc
      _ = (n-1+1) * (n-1) := congrArg (fun m => m * (n-1)) hn
      _ = _ := by ring
  exact Nat.add_right_cancel (d.trans ar)

theorem all_rows : budget (query r) = (n-1)^2 + 1 := by
  let facets : Finset (Face n) := Finset.univ.image facet
  have incl : facets ⊆ Finset.univ.erase Finset.univ := by
    intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_erase.mpr
      ⟨Finset.ssubset_univ_iff.mp (Finset.erase_ssubset (Finset.mem_univ _)),Finset.mem_univ _⟩
  have cover : (∑ S ∈ facets, need (query r) S) =
      ∑ S ∈ Finset.univ.erase Finset.univ, need (query r) S := by
    refine Finset.sum_subset incl ?_
    intro S hS hno
    apply need_lower r (Finset.mem_erase.mp hS).1
    exact fun i e => hno (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)
  unfold budget
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ Finset.univ),← cover,
    Finset.sum_image (Finset.erase_injOn _),facets_sum,need_full]

theorem space_minimum :
    IsLeast {m | ∃ P : Table m n, Preserves (query r) P} ((n-1)^2 + 1) := by
  rw [← all_rows r]
  exact exact_minimum _

theorem five_vs_three :
    IsLeast {m | ∃ P : Table m 3, Preserves (query 2) P} 5 ∧
    IsLeast {m | ∃ P : Table m 3, SameMaps 2 P} 3 :=
  ⟨space_minimum (2 : Fin 3),map_minimum (2 : Fin 3)⟩

/-- The two optimizations with the witnesses and quantifiers exposed.
The map comparison uses one table for all widths and all maps simultaneously. -/
theorem both_objectives :
    (∃ P : Table ((n-1)^2 + 1) n, ∀ S,
      hidden (readTable P) S = hidden (query r) S) ∧
    (∀ m, ∀ P : Table m n, (∀ S, hidden (readTable P) S = hidden (query r) S) →
      (n-1)^2 + 1 ≤ m) ∧
    (∀ k, ∀ A : Counter n k, Online (query r) A ↔ Online (readTable (identityTable n)) A) ∧
    (∀ m, ∀ P : Table m n,
      (∀ k, ∀ A : Counter n k, Online (query r) A ↔ Online (readTable P) A) → n ≤ m) :=
  ⟨(space_minimum r).1,fun _ P h => (space_minimum r).2 ⟨P,h⟩,
    identity_same r,fun _ P h => (map_minimum r).2 ⟨P,h⟩⟩

/-- For every factor B a single query exhibits both exact optima with
ratio greater than B. -/
theorem unbounded_ratio (B : ℕ) :
    ∃ n : ℕ, ∃ r : Fin n, ∃ a b : ℕ,
      IsLeast {m | ∃ P : Table m n, Preserves (query r) P} a ∧
      IsLeast {m | ∃ P : Table m n, SameMaps r P} b ∧
      0 < b ∧ B*b < a := by
  let r : Fin (B+3) := ⟨0,by omega⟩
  refine ⟨B+3,r,_,_,space_minimum r,map_minimum r,by omega,?_⟩
  rw [show B+3-1 = B+2 from rfl]
  nlinarith

end
end SSM.FaceMinimalExample
#print axioms SSM.FaceMinimalExample.online_iff_injective
#print axioms SSM.FaceMinimalExample.map_minimum
#print axioms SSM.FaceMinimalExample.space_minimum
#print axioms SSM.FaceMinimalExample.five_vs_three
#print axioms SSM.FaceMinimalExample.both_objectives
#print axioms SSM.FaceMinimalExample.unbounded_ratio
