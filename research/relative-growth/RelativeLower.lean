import RelativeCore

/-! A grid of genuine histories in a single old future class. -/
namespace SSM.Relative
noncomputable section
open SSM.Semantic SSM.Growth
open scoped Classical BigOperators
variable {n : ℕ} {Y Z : Type} (f : Counts n → Y) (g : Counts n → Z)

/-- Choose actual collision pairs. Multiplicities can vary independently
without changing the old state. The baseline is common to the whole grid. -/
theorem grid_points {ι : Type} (S : Face n) (u v : ι → Counts n)
    (hu : ∀ i, On S (u i)) (hv : ∀ i, On S (v i)) (ok : ∀ i, Future f (u i) (v i))
    (B : ℕ) (t : ι → Fin (B+1)) (I : Finset ι) :
    ∃ x : Counts n, On S x ∧
      Future f x (∑ i ∈ I, B • v i) ∧
      mass x ≤ (∑ i ∈ I, (mass (u i)+mass (v i))) * B ∧
      vec x = vec (∑ i ∈ I, B • v i) +
        ∑ i ∈ I, ((t i).val : ℚ) • (vec (u i) - vec (v i)) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨0,fun _ _ => rfl,by simp [Future],by simp [mass],by simp⟩
  | @insert i I hi ih =>
    obtain ⟨x,onx,eq,len,out⟩ := ih
    let k := (t i).val
    let m := B-k
    have hk : k ≤ B := Nat.le_of_lt_succ (t i).isLt
    have hm : m ≤ B := Nat.sub_le _ _
    have es : k+m=B := Nat.add_sub_of_le hk
    have e : Future f (k • u i + m • v i) (B • v i) := by
      have h := plus f (scale f (ok i) k) (show Future f (m • v i) (m • v i) from fun _ => rfl)
      rwa [← add_smul,es] at h
    refine ⟨k • u i + m • v i + x,?_,?_,?_,?_⟩
    · intro j hj
      simp [hu i j hj,hv i j hj,onx j hj]
    · rw [Finset.sum_insert hi]
      exact plus f e eq
    · rw [mass_add,mass_add,mass_smul,mass_smul,Finset.sum_insert hi,add_mul,add_mul,
        mul_comm (mass (u i)) B, mul_comm (mass (v i)) B]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hk)
        (Nat.mul_le_mul_right _ hm)) len
    · have hsum : (B:ℚ) = (k:ℚ)+(m:ℚ) := by exact_mod_cast es.symm
      rw [vec_add,vec_add,vec_scale,vec_scale,out,Finset.sum_insert hi,Finset.sum_insert hi,
        vec_add,vec_scale,hsum,add_smul,smul_sub]
      change _ = _ + ((k:ℚ) • vec (u i) - (k:ℚ) • vec (v i) + _)
      abel

theorem grid (S : Face n) :
    ∃ C : ℕ, ∀ B : ℕ, ∃ a, (B+1)^localRank f g S ≤ (fibre f g (C*B) a).card := by
  let T := observe g S
  obtain ⟨b,sub,span,ind⟩ := exists_linearIndependent ℚ (T '' moves f S)
  letI : Finite b := ind.finite
  letI : Fintype b := Fintype.ofFinite _
  have dim : localRank f g S = Fintype.card b := by
    unfold localRank variation SSM.Semantic.hidden
    rw [Submodule.map_span,← span]
    have eq : Set.range (fun i : b => i.val) = b := by ext i; simp
    have e := finrank_span_eq_card ind
    rw [eq] at e
    exact e
  have pairs (i : b) : ∃ u v, On S u ∧ On S v ∧ Future f u v ∧
      T (vec u - vec v) = i.val := by
    obtain ⟨w,⟨u,v,onU,onV,rel,rfl⟩,h⟩ := sub i.property
    exact ⟨u,v,onU,onV,rel,h⟩
  choose u v hu hv eq ev using pairs
  refine ⟨∑ i, (mass (u i)+mass (v i)),?_⟩
  intro B
  let a := ∑ i, B • v i
  refine ⟨a,?_⟩
  choose x hx same len out using fun t =>
    grid_points f S u v hu hv eq B t Finset.univ
  have image (t : b → Fin (B+1)) :
      T (vec (x t)) = T (vec a) + ∑ i : b, ((t i).val : ℚ) • i.val := by
    rw [out,map_add,map_sum]
    simp only [map_smul,ev,a]
  have inj : Function.Injective (fun t => residual g (x t)) := by
    intro s t h
    have mem : vec (x s) - vec (x t) ∈ hidden g S :=
      Submodule.subset_span ⟨_,_,hx s,hx t,(residual_eq _ _ _).mp h,rfl⟩
    have e : T (vec (x s) - vec (x t)) = 0 := (observe_zero _ _ _).mpr mem
    rw [map_sub,sub_eq_zero,image,image] at e
    have equal := (Fintype.linearIndependent_iffₛ.mp ind)
      (fun i => ((s i).val:ℚ)) (fun i => ((t i).val:ℚ)) (add_left_cancel e)
    funext i
    apply Fin.ext
    have hq : ((s i).val : ℚ) = ((t i).val : ℚ) := equal i
    exact_mod_cast hq
  have le := Finset.card_le_card_of_injOn (s:=Finset.univ)
    (t:=fibre f g ((∑ i, (mass (u i)+mass (v i)))*B) a) (fun t => residual g (x t))
    (fun t _ => (mem_fibre _ _ _ _ _).mpr ⟨x t,len t,same t,rfl⟩) inj.injOn
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,← dim] using le

theorem translate (b : Counts n) (N : ℕ) (a : Counts n) :
    (fibre (residual f b) (residual g b) N a).card ≤ ambiguity f g (mass b+N) := by
  refine le_trans (Finset.card_le_card ?_) (fibre_le f g _ (b+a))
  intro v hv
  obtain ⟨x,hx,rel,rfl⟩ := (mem_fibre _ _ _ _ _).mp hv
  refine (mem_fibre _ _ _ _ _).mpr ⟨b+x,?_,(shifted _ _ _ _).mp rel,?_⟩
  · rw [mass_add]
    exact Nat.add_le_add_left hx _
  · funext z
    simp [residual,add_assoc]

theorem grid_at_cost :
    ∃ K : ℕ, 0 < K ∧ ∀ B : ℕ, (B+1)^cost f g ≤ ambiguity f g (K*(B+1)) := by
  obtain ⟨b,S,dim⟩ := cost_witness f g
  obtain ⟨C,hC⟩ := grid (residual f b) (residual g b) S
  refine ⟨mass b+C+1,by omega,?_⟩
  intro B
  obtain ⟨a,ha⟩ := hC B
  rw [dim] at ha
  apply ha.trans
  apply (translate f g b _ a).trans
  apply ambiguity_mono
  nlinarith

theorem lower : ∃ D : ℕ, ∀ N : ℕ, (N+1)^cost f g ≤ D * ambiguity f g N := by
  obtain ⟨K,hK,grid'⟩ := grid_at_cost f g
  refine ⟨(K*2)^cost f g,?_⟩
  intro N
  by_cases h : K ≤ N
  · have pos : 1 ≤ N / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa)
    let B := N / K - 1
    have e : B+1=N/K := Nat.sub_add_cancel pos
    have len : K*(B+1) ≤ N := by rw [e]; exact Nat.mul_div_le _ _
    have z : N+1 ≤ (K*2)*(B+1) := by
      have hn := Nat.lt_mul_div_succ N hK
      rw [e,mul_assoc]
      exact le_trans hn (Nat.mul_le_mul_left K (by omega))
    have a := Nat.pow_le_pow_left z (cost f g)
    rw [mul_pow] at a
    exact a.trans (Nat.mul_le_mul_left _ ((grid' B).trans (ambiguity_mono _ _ len)))
  · have lo := Nat.pow_le_pow_left (show N+1 ≤ K*2 by omega) (cost f g)
    exact lo.trans (Nat.le_mul_of_pos_right _ (ambiguity_pos _ _ _))

end
end SSM.Relative
