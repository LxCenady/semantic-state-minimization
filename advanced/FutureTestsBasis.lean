import FutureTests

/-! Selection in the span of the actual restricted cross products.
The basis can shrink when the domain is thin. -/
namespace SSM.FutureTests.Model
noncomputable section
open scoped Classical BigOperators
variable {P d : ℕ} (M : Model P d) {p q : Fin P}

abbrev Pair (p : Fin P) := M.Point p × M.Point p

theorem eval_cont (B : Form d) : Continuous (fun z : M.Pair p =>
    B (lift z.1.val) (lift z.2.val)) := by
  let C : H d →L[ℝ] H d →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have h : Continuous fun z : M.Pair p => (lift z.1.val,lift z.2.val) := by
    exact (continuous_lift.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_lift.comp (continuous_subtype_val.comp continuous_snd))
  exact C.continuous₂.comp h

def restrict (p : Fin P) : M.field p →ₗ[ℝ] C(M.Pair p,ℝ) where
  toFun B := ⟨fun z => B.val (lift z.1.val) (lift z.2.val),M.eval_cont B.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M}
def Exp.asForm (t : M.Exp p) : M.field p :=
  ⟨t.form,Submodule.subset_span (Set.mem_range_self t)⟩

def Exp.cross (t : M.Exp p) : C(M.Pair p,ℝ) := M.restrict p t.asForm

theorem Exp.cross_eq (t : M.Exp p) (x y : M.Point p) :
    t.cross (x,y) = (t.answer x - t.answer y) * (t.denom x * t.denom y) := by
  change t.u (lift x) * t.denom y - t.denom x * t.u (lift y) = _
  rw [answer,answer]
  field_simp [(t.positive x).ne',(t.positive y).ne']

theorem dim_aux {I X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y) (a : I → X)
    (ind : LinearIndependent ℝ (L ∘ a)) {n : ℕ} (h : Module.finrank ℝ X ≤ n) :
    Finite I ∧ ∀ _ : Fintype I, Fintype.card I ≤ n := by
  have independent := LinearIndependent.of_comp L ind
  exact ⟨independent.finite,fun _ => independent.fintype_card_le_finrank.trans h⟩

theorem count_aux {I : Type} {a : I → M.Exp p}
    (ind : LinearIndependent ℝ (Exp.cross ∘ a)) :
    Finite I ∧ ∀ _ : Fintype I, Fintype.card I ≤ (d+1).choose 2 := by
  apply dim_aux (M.restrict p) (Exp.asForm ∘ a) _ (M.field_dim p)
  rw [show M.restrict p ∘ (Exp.asForm ∘ a) = Exp.cross ∘ a from rfl]
  exact ind

variable (M)
structure Tests (p : Fin P) where
  I : Type
  finite : Fintype I
  test : I → M.Exp p
  ind : LinearIndependent ℝ (Exp.cross ∘ test)
  spans : Submodule.span ℝ (Set.range (Exp.cross ∘ test)) =
    Submodule.span ℝ (Set.range (Exp.cross (M:=M) (p:=p)))

attribute [instance] Tests.finite

theorem tests_exist (p : Fin P) : Nonempty (M.Tests p) := by
  obtain ⟨I,a,_,span,ind⟩ := exists_linearIndependent' ℝ (Exp.cross (M:=M) (p:=p))
  letI := (count_aux ind).1
  exact ⟨⟨I,Fintype.ofFinite I,a,ind,span⟩⟩

def select (p : Fin P) := Classical.choice (M.tests_exist p)

variable {M}
theorem Tests.count (T : M.Tests p) : Fintype.card T.I ≤ (d+1).choose 2 := by
  exact (count_aux T.ind).2 T.finite

abbrev Family (M : Model P d) := ∀ p, M.Tests p

theorem total_count (T : M.Family) :
    ∑ p, Fintype.card (T p).I ≤ P * (d+1).choose 2 := by
  calc
    _ ≤ ∑ _ : Fin P, (d+1).choose 2 := Finset.sum_le_sum fun p _ => (T p).count
    _ = _ := by simp

namespace Tests
variable (T : M.Tests p)

def sig (x : M.Point p) : T.I → ℝ := fun i => (T.test i).answer x

theorem sig_cont : Continuous T.sig := continuous_pi fun i => (T.test i).continuous

theorem in_span (t : M.Exp p) :
    t.cross ∈ Submodule.span ℝ (Set.range (Exp.cross ∘ T.test)) := by
  rw [T.spans]
  exact Submodule.subset_span (Set.mem_range_self t)

theorem determines (x y : M.Point p) (h : T.sig x = T.sig y) (t : M.Exp p) :
    t.answer x = t.answer y := by
  have hz : ∀ g ∈ Submodule.span ℝ (Set.range (Exp.cross ∘ T.test)), g (x,y) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i,rfl⟩ := hf
      have eq : (T.test i).answer x = (T.test i).answer y := congrFun h i
      simp only [Function.comp_apply,Exp.cross_eq,eq,sub_self,zero_mul]
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha,hb]
    | smul _ _ _ ha => simp [ha]
  have e := hz _ (T.in_span t)
  rw [Exp.cross_eq] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_pos (t.positive x) (t.positive y)).ne')

end Tests

theorem finite_tests (M : Model P d) :
    ∃ T : M.Family, (∑ p, Fintype.card (T p).I) ≤ P * (d+1).choose 2 ∧
      ∀ p (x y : M.Point p), (T p).sig x = (T p).sig y →
        ∀ t : M.Exp p, t.answer x = t.answer y :=
  ⟨M.select,total_count M.select,fun p => (M.select p).determines⟩

end
end SSM.FutureTests.Model
#print axioms SSM.FutureTests.Model.finite_tests