import FaceMinimal
import Mathlib.Combinatorics.SetFamily.LYM

/-! A sharp upper bound on the minimum row count for preserving every
rational face kernel. First nonzero coordinates assign each new row to a
letter. For any one letter the charged faces form an antichain. -/
namespace SSM.FaceAntichain
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FaceTests SSM.FaceMinimal SSM.FixedMatrix
variable {n m : ℕ} {Y : Type}

def unitAt (i : Fin n) : Space n := Pi.basisFun ℚ (Fin n) i

variable (U : Submodule ℚ (Test n))

/-- The flag obtained by requiring zero coefficients before t. -/
def stage (t : ℕ) : Submodule ℚ (Test n) where
  carrier := {L | L ∈ U ∧ ∀ j : Fin n, j.val < t → L (unitAt j) = 0}
  zero_mem' := ⟨U.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro L M ⟨hL,x⟩ ⟨hM,y⟩
    exact ⟨U.add_mem hL hM,fun j hj => by simp [x j hj,y j hj]⟩
  smul_mem' := by
    rintro c L ⟨hL,x⟩
    exact ⟨U.smul_mem c hL,fun j hj => by simp [x j hj]⟩

def Pivot (i : Fin n) : Prop :=
  ∃ L ∈ stage U i.val, L (unitAt i) ≠ 0

theorem stage_zero : stage U 0 = U := by
  ext L
  simp [stage]

theorem stage_end : stage U n = ⊥ := by
  apply bot_unique
  intro L hL
  rw [Submodule.mem_bot]
  exact (Pi.basisFun ℚ (Fin n)).ext fun j => hL.2 j j.isLt

theorem stage_step (i : Fin n) :
    (if Pivot U i then 1 else 0) + Module.finrank ℚ (stage U (i.val+1)) =
      Module.finrank ℚ (stage U i.val) := by
  let a : stage U i.val →ₗ[ℚ] ℚ :=
    { toFun := fun L => L.val (unitAt i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sub : stage U (i.val+1) ≤ stage U i.val :=
    fun _ h => ⟨h.1,fun j hj => h.2 j (by omega)⟩
  have ker : LinearMap.ker a = (stage U (i.val+1)).submoduleOf (stage U i.val) := by
    ext L
    change L.val (unitAt i) = 0 ↔ L.val ∈ stage U (i.val+1)
    constructor
    · intro h
      refine ⟨L.property.1,fun j hj => ?_⟩
      by_cases hi : j = i
      · rwa [hi]
      · exact L.property.2 j (by omega)
    · exact fun h => h.2 i (by omega)
  have range : Module.finrank ℚ (LinearMap.range a) = if Pivot U i then 1 else 0 := by
    have hi := (LinearMap.range a).finrank_le
    rw [Module.finrank_self] at hi
    split
    · next h =>
      obtain ⟨L,hL,ne⟩ := h
      have nz : Module.finrank ℚ (LinearMap.range a) ≠ 0 := by
        rw [Ne,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
        intro e
        exact ne (DFunLike.congr_fun e ⟨L,hL⟩)
      omega
    · next h =>
      rw [Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
      exact LinearMap.ext fun L => by
        by_contra e
        exact h ⟨L.val,L.property,e⟩
  have d := a.finrank_range_add_finrank_ker
  rw [range,ker,(Submodule.submoduleOfEquivOfLe sub).finrank_eq] at d
  exact d

theorem pivots_count : (∑ i, if Pivot U i then 1 else 0 : ℕ) = Module.finrank ℚ U := by
  let d := fun j => Module.finrank ℚ (stage U j)
  have e : (∑ i, if Pivot U i then 1 else 0 : ℕ) + (∑ i : Fin n, d (i.val+1)) =
      ∑ i : Fin n, d i.val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => stage_step U i
  have t := (Finset.sum_range_succ' d n).symm.trans (Finset.sum_range_succ d n)
  rw [Fin.sum_univ_eq_sum_range (fun i => d (i+1)),Fin.sum_univ_eq_sum_range d] at e
  have b : d 0 = Module.finrank ℚ U := by unfold d; rw [stage_zero]
  have z : d n = 0 := by simp [d,stage_end]
  omega

theorem cut_unit (S : Face n) (i : Fin n) :
    cut S (unitAt i) = if i ∈ S then unitAt i else 0 := by
  funext j
  by_cases hij : j = i
  · subst j
    by_cases hi : i ∈ S <;> simp [cut,hi]
  · by_cases hi : i ∈ S <;> simp [cut,unitAt,hi,Pi.single_apply,hij,Ne.symm hij]

theorem pivot_mono {U V : Submodule ℚ (Test n)} (sub : U ≤ V) {i : Fin n}
    (hi : Pivot U i) : Pivot V i := by
  obtain ⟨L,hL,ne⟩ := hi
  exact ⟨L,⟨sub hL.1,hL.2⟩,ne⟩

variable (f : Counts n → Y)

theorem pivot_mem {S : Face n} {i : Fin n} (hi : Pivot (visible f S) i) : i ∈ S := by
  obtain ⟨L,hL,ne⟩ := hi
  by_contra hn
  apply ne
  have e := DFunLike.congr_fun (supported f hL.1) (unitAt i)
  rw [LinearMap.dualMap_apply,cut_unit,if_neg hn,map_zero] at e
  exact e.symm

theorem pivot_restrict {S T : Face n} {i : Fin n} (sub : S ⊂ T)
    (hi : i ∈ S) (hp : Pivot (visible f T) i) : Pivot (inherited f S) i := by
  obtain ⟨L,hL,ne⟩ := hp
  have le : (visible f T).map (cut S).dualMap ≤ inherited f S :=
    le_iSup_of_le _ (le_iSup_of_le sub le_rfl)
  refine ⟨(cut S).dualMap L,⟨le ⟨L,hL.1,rfl⟩,?_⟩,?_⟩
  · intro j hj
    rw [LinearMap.dualMap_apply,cut_unit]
    split
    · exact hL.2 j hj
    · exact map_zero _
  · rwa [LinearMap.dualMap_apply,cut_unit,if_pos hi]

/-- A pivot in the visible space which is absent from the inherited space. -/
def New (S : Face n) (i : Fin n) :=
  Pivot (visible f S) i ∧ ¬Pivot (inherited f S) i

theorem charge (S : Face n) :
    need f S = ∑ i, if New f S i then 1 else 0 := by
  apply Nat.add_right_cancel (m := Module.finrank ℚ (inherited f S))
  rw [dim_split,← pivots_count,← pivots_count,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Pivot (inherited f S) i
  · simp [New,h,pivot_mono (inherited_le f S) h]
  · simp [New,h]

def family (i : Fin n) : Finset (Face n) := Finset.univ.filter fun S => New f S i

theorem in_family (S : Face n) (i : Fin n) : S ∈ family f i ↔ New f S i := by
  simp [family]

theorem incomparable {i : Fin n} {S T : Face n} (hs : S ∈ family f i)
    (ht : T ∈ family f i) (sub : S ⊆ T) : S = T := by
  have s := (in_family f _ _).mp hs
  have t := (in_family f _ _).mp ht
  by_contra ne
  exact s.2 (pivot_restrict f (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    (pivot_mem f s.1) t.1)

/-- Discard the shared pivot, changing the ground type to the other letters. -/
def omitLetter (i : Fin n) (S : Face n) : Finset {j : Fin n // j ≠ i} :=
  S.subtype fun j => j ≠ i

theorem recover {i : Fin n} {S T : Face n} (hs : S ∈ family f i)
    (ht : T ∈ family f i) (sub : omitLetter i S ⊆ omitLetter i T) : S = T := by
  apply incomparable f hs ht
  intro j hj
  by_cases hi : j = i
  · rw [hi]
    exact pivot_mem f ((in_family f _ _).mp ht).1
  · have g : (⟨j,hi⟩ : {j : Fin n // j ≠ i}) ∈ omitLetter i S :=
      Finset.mem_subtype.mpr hj
    exact Finset.mem_subtype.mp (sub g)

theorem sperner (i : Fin n) :
    (family f i).card ≤ (n-1).choose ((n-1)/2) := by
  let A := (family f i).image (omitLetter i)
  have anti : IsAntichain (· ⊆ ·) A.toSet := by
    intro X hx Y hy ne sub
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hy
    exact ne (congrArg (omitLetter i) (recover f hs ht sub))
  have e : A.card = (family f i).card := by
    apply Finset.card_image_of_injOn
    intro S hs T ht he
    exact recover f hs ht he.le
  have c : Fintype.card {j : Fin n // j ≠ i} = n-1 := by
    simp
  have h := anti.sperner
  rwa [e,c] at h

theorem budget_bound : budget f ≤ n * (n-1).choose ((n-1)/2) := by
  unfold budget
  simp only [charge]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, (family f i).card := by simp [family,Finset.sum_boole]
    _ ≤ ∑ _ : Fin n, (n-1).choose ((n-1)/2) := Finset.sum_le_sum fun i _ => sperner f i
    _ = _ := by simp

theorem bounded_table :
    ∃ m ≤ n * (n-1).choose ((n-1)/2), ∃ P : Table m n,
      ∀ S, hidden (readTable P) S = hidden f S :=
  ⟨budget f,budget_bound f,small f,small_preserves f⟩

/-- Sharpness example. Once the number of distinct letters exceeds the
threshold, the answer becomes permanently absent. -/
def capped (k : ℕ) (x : Counts n) : Option (Counts n) :=
  if (supp x).card ≤ k then some x else none

variable {k : ℕ}

theorem below {S : Face n} (h : S.card ≤ k) :
    hidden (capped k) S = ⊥ := by
  apply (distinguished_iff _ _).mp
  intro x y hx hy e
  have sx := (Finset.card_le_card (on_iff.mp hx)).trans h
  have sy := (Finset.card_le_card (on_iff.mp hy)).trans h
  simpa only [add_zero,capped,if_pos sx,if_pos sy,Option.some.injEq] using e 0

theorem above {S : Face n} (h : k < S.card) {v : Space n} (hv : On S v) :
    v ∈ hidden (capped k) S := by
  obtain ⟨b,x,y,hb,hx,hy,e⟩ := rational_difference S v hv
  let u : Counts n := fun i => if i ∈ S then 1 else 0
  have ex : supp (x+u) = S := pad_support hx
  have ey : supp (y+u) = S := pad_support hy
  have fut : Future (capped k) (x+u) (y+u) := by
    intro z
    have high (a : Counts n) (ha : supp a = S) : ¬(supp (a+z)).card ≤ k := by
      have sub : supp a ⊆ supp (a+z) := by
        intro j hj
        have ne := (Finset.mem_filter.mp hj).2
        simp [supp,ne]
      rw [ha] at sub
      exact not_le.mpr (h.trans_le (Finset.card_le_card sub))
    rw [capped,capped,if_neg (high _ ex),if_neg (high _ ey)]
  apply ((hidden _ _).smul_mem_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
  exact Submodule.subset_span ⟨x+u,y+u,on_iff.mpr ex.le,on_iff.mpr ey.le,fut,
    by rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]⟩

theorem invisible {S : Face n} (h : k < S.card) :
    visible (capped k) S = ⊥ := by
  apply bot_unique
  intro L hL
  rw [Submodule.mem_bot]
  exact LinearMap.ext fun v => (visible_iff _ _ _).mp hL v (above h (cut_on S v))

theorem below_pivot {S : Face n} (h : S.card ≤ k) {i : Fin n} (hi : i ∈ S) :
    Pivot (visible (capped k) S) i := by
  let L : Test n := LinearMap.proj i
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · apply (visible_iff _ _ _).mpr
    intro v hv
    rw [below h,Submodule.mem_bot] at hv
    simpa [L,cut,hi] using congrFun hv i
  · intro j hj
    have ne : i ≠ j := by omega
    simp [L,unitAt,Pi.single_apply,ne,Ne.symm ne]
  · simp [L,unitAt]

theorem new_iff (hkn : k ≤ n) (S : Face n) (i : Fin n) :
    New (capped k) S i ↔ S.card = k ∧ i ∈ S := by
  constructor
  · rintro ⟨p,q⟩
    have hi := pivot_mem _ p
    refine ⟨?_,hi⟩
    rcases lt_trichotomy S.card k with h|h|h
    · have ne : S ≠ Finset.univ := by
        intro e
        rw [e,Finset.card_univ,Fintype.card_fin] at h
        omega
      obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr ne)
      have low : (insert j S).card ≤ k := by rw [Finset.card_insert_of_not_mem hj]; omega
      exact False.elim (q (pivot_restrict _ (Finset.ssubset_insert hj) hi
        (below_pivot low (Finset.mem_insert_of_mem hi))))
    · exact h
    · obtain ⟨L,hL,nz⟩ := p
      have hz := hL.1
      rw [invisible h,Submodule.mem_bot] at hz
      exact False.elim (nz (by rw [hz]; rfl))
  · rintro ⟨e,hi⟩
    refine ⟨below_pivot e.le hi,?_⟩
    rintro ⟨L,hL,nz⟩
    have b : inherited (capped k) S ≤ ⊥ := by
      refine iSup_le fun T => iSup_le fun sub => ?_
      rw [invisible (e.ge.trans_lt (Finset.card_lt_card sub)),Submodule.map_bot]
    have hz : L = 0 := b hL.1
    exact nz (by rw [hz]; rfl)

theorem capped_count (hkn : k ≤ n) :
    budget (capped (n := n) k) = n.choose k * k := by
  have per (S : Face n) : need (capped k) S = if S.card = k then k else 0 := by
    rw [charge]
    by_cases h : S.card = k
    · simp [new_iff hkn,h,Finset.sum_boole]
    · simp [new_iff hkn,h]
  have level : (Finset.univ.filter fun S : Face n => S.card = k) =
      Finset.univ.powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard]
  unfold budget
  simp only [per]
  rw [← Finset.sum_filter,level,Finset.sum_const,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem sharp (n : ℕ) :
    budget (capped (n := n) ((n-1)/2+1)) = n * (n-1).choose ((n-1)/2) := by
  cases n with
  | zero => exact Nat.eq_zero_of_le_zero (budget_bound _)
  | succ t =>
    rw [capped_count (by omega),Nat.succ_sub_one]
    exact (Nat.succ_mul_choose_eq t (t/2)).symm

theorem worst_case (n : ℕ) :
    IsGreatest {a : ℕ | ∃ (Y : Type) (g : Counts n → Y),
      IsLeast {m | ∃ P : Table m n, ∀ S, hidden (readTable P) S = hidden g S} a}
      (n * (n-1).choose ((n-1)/2)) := by
  constructor
  · refine ⟨_,capped ((n-1)/2+1),?_⟩
    rw [← sharp n]
    exact exact_minimum _
  · rintro a ⟨Z,g,h⟩
    obtain ⟨m,b,P,p⟩ := bounded_table g
    exact le_trans (h.2 ⟨P,p⟩) b

end
end SSM.FaceAntichain
#print axioms SSM.FaceAntichain.pivots_count
#print axioms SSM.FaceAntichain.charge
#print axioms SSM.FaceAntichain.sperner
#print axioms SSM.FaceAntichain.budget_bound
#print axioms SSM.FaceAntichain.new_iff
#print axioms SSM.FaceAntichain.sharp
#print axioms SSM.FaceAntichain.worst_case
