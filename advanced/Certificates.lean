import Past
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Certificates for the normalized reward space. The maximum principle
uses strong connectivity of the original graph, never of the pair graph. -/
namespace SSM.Certificates
noncomputable section
open scoped Classical BigOperators
variable {Q A : Type} [Fintype Q] [Fintype A] (step : Q → A → Q)
def Connected : Prop := ∀ p q, ∃ w : List A, w.foldl step p = q
abbrev Pair (j : ℕ) := {x : Q × Q // Past.Block step j x.1 x.2}
abbrev Edge (j : ℕ) := Pair step j × A

def gap (j : ℕ) (f : Q → ℚ) (x : Pair step j) := f x.val.1 - f x.val.2

def next (j : ℕ) (x : Pair step j) (a : A) : Pair step j :=
  ⟨(step x.val.1 a,step x.val.2 a),Past.finer step (Past.image step x.property a)⟩

/-- A maximal gap propagates along every letter. Route its first vertex to
a global minimum of f. This forces every gap to vanish by symmetry. -/
theorem harmonic (conn : Connected step) (j : ℕ) (f : Q → ℚ)
    (bal : ∀ x : Pair step j, ∑ a : A, (gap step j f x - gap step j f (next step j x a)) = 0)
    (x : Pair step j) : gap step j f x = 0 := by
  let g := gap step j f
  obtain ⟨b,_,mx⟩ := Finset.exists_max_image Finset.univ g ⟨x,Finset.mem_univ x⟩
  have le (y) : g y ≤ g b := mx y (Finset.mem_univ y)
  have prop (y) (hy : g y = g b) (a : A) : g (next step j y a) = g b := by
    have pos (a : A) (_ : a ∈ Finset.univ) : 0 ≤ g y - g (next step j y a) :=
      sub_nonneg.mpr ((le _).trans_eq hy.symm)
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg pos).mp (bal y) a
      (Finset.mem_univ a))).symm.trans hy
  have path (w : List A) (y) (hy : g y = g b) :
      ∃ z, g z = g b ∧ z.val.1 = w.foldl step y.val.1 := by
    induction w generalizing y with
    | nil => exact ⟨y,hy,rfl⟩
    | cons a w ih => exact ih (next step j y a) (prop y hy a)
  obtain ⟨p,_,mn⟩ := Finset.exists_min_image Finset.univ f ⟨x.val.1,Finset.mem_univ _⟩
  obtain ⟨w,hw⟩ := conn b.val.1 p
  obtain ⟨z,hz,he⟩ := path w b rfl
  have up : g b ≤ 0 := by
    rw [← hz]
    exact sub_nonpos.mpr ((congrArg f (he.trans hw)).le.trans (mn _ (Finset.mem_univ _)))
  apply le_antisymm ((le x).trans up)
  have rev := (le ⟨(x.val.2,x.val.1),Past.Block.flip x.property⟩).trans up
  exact sub_nonneg.mpr (sub_nonpos.mp rev)

variable {V : Type} [AddCommGroup V] [Module ℚ V]
def diff (j : ℕ) (w : Q → A → V) (e : Edge step j) :=
  w e.1.val.1 e.2 - w e.1.val.2 e.2

def boundary (j : ℕ) (e : Edge step j) : Q → ℚ :=
  Pi.single e.1.val.1 1 - Pi.single e.1.val.2 1 -
  (Pi.single (step e.1.val.1 e.2) 1 - Pi.single (step e.1.val.2 e.2) 1)

theorem single_lc {ι : Type} [Fintype ι] (u : ι → V) (i : ι) :
    Fintype.linearCombination ℚ u (Pi.single i 1) = u i := by
  rw [Fintype.linearCombination_apply,Finset.sum_eq_single i]
  · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

omit [Fintype Q] in
theorem factor {ι : Type} [Fintype ι] (B : ι → Q → ℚ) (Y : ι → V)
    (φ : V →ₗ[ℚ] ℚ)
    (h : φ ∈ ((LinearMap.ker (Fintype.linearCombination ℚ B)).map
      (Fintype.linearCombination ℚ Y)).dualAnnihilator) :
    ∃ v : (Q → ℚ) →ₗ[ℚ] ℚ, ∀ i, φ (Y i) = v (B i) := by
  let b := Fintype.linearCombination ℚ B
  let y := Fintype.linearCombination ℚ Y
  obtain ⟨s,hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨v,hv⟩ := LinearMap.exists_extend ((φ.comp y).comp s)
  refine ⟨v,fun i => ?_⟩
  let c : ι → ℚ := Pi.single i 1
  have hker : c - s (b.rangeRestrict c) ∈ LinearMap.ker b := by
    have hr : b.rangeRestrict (s (b.rangeRestrict c)) = b.rangeRestrict c :=
      LinearMap.congr_fun hs _
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact (congrArg Subtype.val hr).symm
  have hz := (Submodule.mem_dualAnnihilator _).mp h _
    (Submodule.mem_map.mpr ⟨_,hker,rfl⟩)
  have eq : φ (y c) = v (b c) := by
    have ho : v (b c) = φ (y (s (b.rangeRestrict c))) := LinearMap.congr_fun hv (b.rangeRestrict c)
    rw [ho]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  simpa only [b,y,c,single_lc] using eq

def corrected (w : Q → A → V) (z : Q → V) (p : Q) (a : A) :=
  w p a - z p + z (step p a)

def Normal (w : Q → A → V) (z : Q → V) : Prop :=
  ∀ p t, ∑ a, corrected step w z p a = ∑ a, corrected step w z t a

/-- The two linear combinations use coefficient vectors indexed by the
same edges. The right side is exactly the image of cᵀB = 0 under c ↦ cᵀY. -/
theorem certificate_space (conn : Connected step) (j : ℕ)
    (w : Q → A → V) (z : Q → V) (norm : Normal step w z) :
    Submodule.span ℚ (Set.range (diff step j (corrected step w z))) =
      (LinearMap.ker (Fintype.linearCombination ℚ (boundary step j))).map
        (Fintype.linearCombination ℚ (diff step j w)) := by
  let B := boundary step j
  let Y := diff step j w
  let G := diff step j (corrected step w z)
  let X := (LinearMap.ker (Fintype.linearCombination ℚ B)).map (Fintype.linearCombination ℚ Y)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff X (G e)).mp
    intro φ hφ
    obtain ⟨v,hv⟩ := factor B Y φ hφ
    let f (p : Q) := v (Pi.single p 1) - φ (z p)
    have d (x : Pair step j) (a : A) :
        gap step j f x - gap step j f (next step j x a) = φ (G (x,a)) := by
      have eq := hv (x,a)
      simp only [B,Y,boundary,diff,map_sub] at eq
      simp only [gap,f,next,G,diff,corrected,map_sub,map_add]
      linarith
    have bal (x : Pair step j) :
        ∑ a, (gap step j f x - gap step j f (next step j x a)) = 0 := by
      simp_rw [d]
      simp only [G,diff,← map_sum,Finset.sum_sub_distrib,norm x.val.1 x.val.2,sub_self,map_zero]
    rw [← d e.1 e.2,harmonic step conn j f bal,harmonic step conn j f bal,sub_self]
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := Submodule.mem_map.mp hy
    let Z := Fintype.linearCombination ℚ z
    have rel (e : Edge step j) : Y e = G e + Z (B e) := by
      simp only [G,Y,B,Z,boundary,map_sub,single_lc,diff,corrected]
      abel
    have ker : Fintype.linearCombination ℚ B c = 0 := hc
    rw [Fintype.linearCombination_apply] at ker
    have eq : Fintype.linearCombination ℚ Y c = ∑ e, c e • G e := by
      rw [Fintype.linearCombination_apply]
      simp_rw [rel, smul_add]
      rw [Finset.sum_add_distrib]
      have hz := congrArg Z ker
      rw [map_sum,map_zero] at hz
      simp only [map_smul] at hz
      rw [hz,add_zero]
    change Fintype.linearCombination ℚ Y c ∈ Submodule.span ℚ (Set.range G)
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)

/-- Replace the free additive constant by the unknown common outgoing sum.
The resulting endomorphism is injective, hence onto in finite dimension. -/
def system (o : Q) : (Q → V) →ₗ[ℚ] (Q → V) where
  toFun z p := z o + ∑ a, (z p - z (step p a))
  map_add' x y := by
    ext p
    simp only [Pi.add_apply,add_sub_add_comm,Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    ext p
    simp only [Pi.smul_apply,RingHom.id_apply,smul_add,Finset.smul_sum,smul_sub]

theorem system_injective (conn : Connected step) (o : Q) :
    Function.Injective (system (V:=V) step o) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have he (p : Q) : ∑ a, (z p - z (step p a)) = -z o := by
    have h : z o + ∑ a, (z p - z (step p a)) = 0 := congrFun hz p
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  have same (p t : Q) : z p = z t := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro φ
    let f := fun x => φ (z x)
    have bal (x : Pair step 0) :
        ∑ a, (gap step 0 f x - gap step 0 f (next step 0 x a)) = 0 := by
      have eq := congrArg φ ((he x.val.1).trans (he x.val.2).symm)
      rw [map_sum,map_sum] at eq
      rw [← sub_eq_zero,← Finset.sum_sub_distrib] at eq
      refine Eq.trans (Finset.sum_congr rfl ?_) eq
      intro a _
      simp only [gap,f,next,map_sub]
      abel
    rw [map_sub]
    exact harmonic step conn 0 f bal ⟨(p,t),Past.Block.word [] rfl p t⟩
  have h := he o
  have ho : z o = 0 := by
    have zero : (∑ a, (z o - z (step o a))) = 0 :=
      Finset.sum_eq_zero fun a _ => sub_eq_zero.mpr (same o (step o a))
    rw [zero] at h
    exact neg_eq_zero.mp h.symm
  exact funext fun p => (same p o).trans ho

theorem normalize [FiniteDimensional ℚ V] (conn : Connected step) (o : Q) (w : Q → A → V) :
    ∃ z : Q → V, z o = 0 ∧ Normal step w z := by
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (system_injective (V:=V) step conn o)
    (fun p => ∑ a, w p a)
  let z := fun p => y p - y o
  have eq (p) : ∑ a, corrected step w z p a = y o := by
    have h : y o + ∑ a, (y p - y (step p a)) = ∑ a, w p a := congrFun hy p
    have rwc (a) : corrected step w z p a = w p a - (y p - y (step p a)) := by
      unfold corrected z
      abel
    simp_rw [rwc]
    rw [Finset.sum_sub_distrib,← h,add_sub_cancel_right]
  exact ⟨z,sub_self _,fun p t => (eq p).trans (eq t).symm⟩

end
end SSM.Certificates
#print axioms SSM.Certificates.normalize
#print axioms SSM.Certificates.certificate_space
