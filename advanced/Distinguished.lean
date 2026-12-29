import AdaptiveTransfer

/-! Intrinsic characterization of the unrestricted exponent. A face is
distinguished if all distinct count vectors on it can be separated by a
common continuation over the full alphabet. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical BigOperators
open SSM.Adaptive SSM.FixedMatrix

variable {n : ℕ} {Y : Type} (f : Counts n → Y)

def Distinguished (S : Face n) : Prop :=
  ∀ x y, On S x → On S y → Future f x y → x = y

theorem distinguished_iff (S : Face n) : Distinguished f S ↔ hidden f S = ⊥ := by
  constructor
  · intro ok
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hx,hy,rel,rfl⟩
    rw [ok x y hx hy rel,sub_self]
    exact Submodule.zero_mem _
  · intro bot x y hx hy eq
    have h : vec x - vec y ∈ hidden f S :=
      Submodule.subset_span ⟨x,y,hx,hy,eq,rfl⟩
    rw [bot,Submodule.mem_bot,sub_eq_zero] at h
    exact vec_inj h

theorem face_active (S T : Face n) (i : Fin n) :
    ix n (T,i) ∈ active (compile f) S ↔ S ⊆ T := by
  rw [active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · intro h j hj
    by_contra hn
    simpa only [entry, if_neg hn,Option.isSome_none,Bool.false_eq_true] using h j hj
  · intro h j hj
    simp [entry,h hj]

theorem block_eval (S T : Face n) (i : Fin n) (v : Space n) (hv : On S v) :
    (block (compile f) S).mulVecLin v (ix n (T,i)) =
    if S ⊆ T then observe f T v i else 0 := by
  change (∑ j, block (compile f) S (ix n (T,i)) j * v j) = _
  by_cases sub : S ⊆ T
  · rw [if_pos sub]
    have e : Matrix.toLin' (LinearMap.toMatrix' (observe f T)) = observe f T :=
      LinearEquiv.symm_apply_apply _ _
    conv_rhs => rw [← e,Matrix.toLin'_apply]
    change _ = ∑ j, LinearMap.toMatrix' (observe f T) i j * v j
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ∈ S
    · simp [block,face_active,sub,h,row,entry,sub h]
    · simp [hv j h]
  · simp [block,face_active,sub]

theorem block_kernel (S : Face n) (v : Space n) (hv : On S v) :
    (block (compile f) S).mulVecLin v = 0 ↔ v ∈ hidden f S := by
  constructor
  · intro e
    rw [← observe_zero]
    funext i
    simpa only [block_eval f S S i v hv,if_pos (show S ⊆ S from fun _ h => h),Pi.zero_apply]
      using congrFun e (ix n (S,i))
  · intro h
    funext l
    obtain ⟨⟨T,i⟩,rfl⟩ := (ix n).surjective l
    rw [block_eval f S T i v hv]
    split
    · rename_i sub
      rw [(observe_zero _ _ _).mpr (hidden_mono f sub h)]
      rfl
    · rfl

theorem distinguished_le (S : Face n) (h : Distinguished f S) : S.card ≤ degree f := by
  let M := block (compile f) S
  have ind : LinearIndependent ℚ (fun j : S => M.col j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let v : Space n := fun j => if h : j ∈ S then g ⟨j,h⟩ else 0
    have hv : On S v := fun j hj => by simp [v,hj]
    have e : M.mulVecLin v = 0 := by
      funext k
      have eq := congrFun hg k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
      change (∑ j, M k j * v j) = 0
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (show ∀ j ∈ Finset.univ, j ∉ S → M k j * v j = 0 from fun j _ hj => by rw [hv j hj,mul_zero])]
      rw [← S.sum_attach]
      change (∑ j : S, M k j.val * v j.val) = 0
      simpa only [Matrix.col,v,dif_pos (Subtype.property _),Subtype.coe_eta,mul_comm] using eq
    have mem := (block_kernel f S v hv).mp e
    rw [(distinguished_iff f S).mp h,Submodule.mem_bot] at mem
    simpa [v] using congrFun mem i.val
  have le : S.card ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,← Fintype.card_coe,← finrank_span_eq_card ind]
    exact Submodule.finrank_mono (Submodule.span_mono (by
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩))
  exact le.trans (Finset.le_sup (f:=fun T => (block (compile f) T).rank) (Finset.mem_univ S))

/-- A maximum-rank block contains a set of independent columns whose
event types alone produce that many independent unbounded counts. -/
theorem attained :
    ∃ T : Face n, Distinguished f T ∧ T.card = degree f := by
  obtain ⟨S,_,mx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun S => (block (compile f) S).rank)
  let M := block (compile f) S
  obtain ⟨b,sub,span,ind⟩ := exists_linearIndependent ℚ (Set.range M.col)
  letI : Fintype b := ((Set.finite_range M.col).subset sub).fintype
  have card : M.rank = Fintype.card b := by
    rw [Matrix.rank_eq_finrank_span_cols,← span]
    have eq : Set.range (fun i : b => i.val) = b := by ext; simp
    have hcard := finrank_span_eq_card ind
    rw [eq] at hcard
    exact hcard
  choose j hj using fun i : b => sub i.property
  have inj : Function.Injective j := by
    intro i k h
    apply Subtype.ext
    rw [← hj,← hj,h]
  let T := Finset.univ.image j
  have incl : T ⊆ S := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    by_contra hn
    apply ind.ne_zero i
    rw [← hj i]
    funext a
    simp [M,Matrix.col,block,hn]
  refine ⟨T,?_,?_⟩
  · intro x y hx hy rel
    let v := vec x - vec y
    have hv : On T v := fun i h => by simp [v,vec,hx i h,hy i h]
    have onS : On S v := fun i h => hv i (fun hi => h (incl hi))
    have mem : v ∈ hidden f T := Submodule.subset_span ⟨x,y,hx,hy,rel,rfl⟩
    have vanish : M.mulVecLin v = 0 := (block_kernel f S v onS).mpr (hidden_mono f incl mem)
    have sum : ∑ i : b, v (j i) • i.val = 0 := by
      funext a
      have e : (∑ l, M a l * v l) = 0 := congrFun vanish a
      rw [← Finset.sum_subset (Finset.subset_univ T)
        (show ∀ l ∈ Finset.univ, l ∉ T → M a l * v l = 0 from fun l _ h => by rw [hv l h,mul_zero])] at e
      unfold T at e
      rw [Finset.sum_image inj.injOn] at e
      rw [Pi.zero_apply,← e,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply,smul_eq_mul,← hj i,mul_comm]
      rfl
    have zero := (Fintype.linearIndependent_iff.mp ind) (fun i => v (j i)) sum
    apply vec_inj
    apply sub_eq_zero.mp
    funext i
    by_cases hi : i ∈ T
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hi
      exact zero l
    · exact hv i hi
  · unfold T
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← card]
    exact mx.symm

/-- This formulation uses only counts, future answers and finite sets
of event types. It is independent of the chosen quotient splittings. -/
theorem intrinsic_degree :
    IsGreatest {k : ℕ | ∃ S : Face n, Distinguished f S ∧ S.card = k} (degree f) := by
  refine ⟨attained f,?_⟩
  rintro _ ⟨S,h,rfl⟩
  exact distinguished_le f S h

end
end SSM.Semantic
#print axioms SSM.Semantic.intrinsic_degree
