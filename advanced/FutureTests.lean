import Mathlib.Tactic

/-! Legal public-phase paths and their exact fractional-linear observations.
An edge alphabet may be infinite. The extra homogeneous coordinate is first. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
variable {d P : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev H (d : ℕ) := Vec (d+1)
abbrev Row (d : ℕ) := H d →ₗ[ℝ] ℝ
abbrev Form (d : ℕ) := H d →ₗ[ℝ] H d →ₗ[ℝ] ℝ

def lift (x : Vec d) : H d := Fin.cons 1 x

theorem continuous_lift : Continuous (lift (d:=d)) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => simp [lift,continuous_const]
  | succ i => simpa [lift] using (continuous_apply i (π := fun _ : Fin d => ℝ))

structure Model (P d : ℕ) where
  X : Fin P → Set (Vec d)
  compact : ∀ p, IsCompact (X p)
  inhabited : ∀ p, (X p).Nonempty
  Edge : Fin P → Fin P → Type
  matrix : ∀ {p q}, Edge p q → H d →ₗ[ℝ] H d
  valid : ∀ {p q} (e : Edge p q) (x : X p), ∃ y : X q, matrix e (lift x) = lift y
  reads : Fin P → ℕ
  num : ∀ p, Fin (reads p) → Row d
  den : ∀ p, Fin (reads p) → Row d
  pos : ∀ p j (x : X p), 0 < den p j (lift x)

namespace Model
variable (M : Model P d) {p q r s : Fin P}

abbrev Point (p : Fin P) := ↥(M.X p)
abbrev Menu (p : Fin P) := Fin (M.reads p)

instance pointCompact (p : Fin P) : CompactSpace (M.Point p) :=
  isCompact_iff_compactSpace.mp (M.compact p)

instance pointNonempty (p : Fin P) : Nonempty (M.Point p) :=
  (M.inhabited p).to_subtype

def step (e : M.Edge p q) (x : M.Point p) : M.Point q := (M.valid e x).choose

theorem step_lift (e : M.Edge p q) (x : M.Point p) :
    M.matrix e (lift x) = lift (M.step e x) := (M.valid e x).choose_spec

inductive Path : Fin P → Fin P → Type
  | nil (p) : Path p p
  | cons {p q r} : M.Edge p q → Path q r → Path p r

variable {M}

def Path.len : {p q : Fin P} → M.Path p q → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ v => v.len + 1

def Path.run : {p q : Fin P} → M.Path p q → M.Point p → M.Point q
  | _,_,.nil _,x => x
  | _,_,.cons e v,x => v.run (M.step e x)

def Path.hom : {p q : Fin P} → M.Path p q → H d →ₗ[ℝ] H d
  | _,_,.nil _ => LinearMap.id
  | _,_,.cons e v => v.hom.comp (M.matrix e)

theorem Path.lift_run (v : M.Path p q) (x : M.Point p) :
    v.hom (lift x) = lift (v.run x) := by
  induction v with
  | nil => rfl
  | cons e v ih => rw [hom,LinearMap.comp_apply,step_lift,ih]; rfl

def Path.append : {p q : Fin P} → M.Path p q → M.Path q r → M.Path p r
  | _,_,.nil _,v => v
  | _,_,.cons e u,v => .cons e (u.append v)

theorem Path.run_append (u : M.Path p q) (v : M.Path q r) (x : M.Point p) :
    (u.append v).run x = v.run (u.run x) := by
  induction u with
  | nil => rfl
  | cons e u ih => simp only [append,run,ih]

theorem Path.len_append (u : M.Path p q) (v : M.Path q r) :
    (u.append v).len = u.len + v.len := by
  induction u with
  | nil => simp [len,append]
  | cons e u ih => simp only [len,append,ih]; omega

theorem Path.split (u : M.Path p q) (t : ℕ) (h : t ≤ u.len) :
    ∃ r, ∃ v : M.Path p r, ∃ w : M.Path r q, v.len = t ∧ u = v.append w := by
  induction u generalizing t with
  | nil p => exact ⟨p,.nil p,.nil p,Nat.eq_zero_of_le_zero h |>.symm,rfl⟩
  | @cons p q r e u ih =>
    cases t with
    | zero => exact ⟨p,.nil p,.cons e u,rfl,rfl⟩
    | succ t =>
      obtain ⟨s,v,w,eq,rfl⟩ := ih t (Nat.le_of_succ_le_succ h)
      exact ⟨s,.cons e v,w,by rw [len,eq],rfl⟩

variable (M)
structure Exp (p : Fin P) where
  dest : Fin P
  path : M.Path p dest
  read : M.Menu dest

variable {M}

def Exp.before (t : M.Exp q) (u : M.Path p q) : M.Exp p :=
  ⟨t.dest,u.append t.path,t.read⟩

def Exp.u (t : M.Exp p) := (M.num t.dest t.read).comp t.path.hom
def Exp.v (t : M.Exp p) := (M.den t.dest t.read).comp t.path.hom
def Exp.denom (t : M.Exp p) (x : M.Point p) : ℝ := t.v (lift x)
def Exp.answer (t : M.Exp p) (x : M.Point p) : ℝ := t.u (lift x) / t.denom x

theorem Exp.denom_run (t : M.Exp p) (x : M.Point p) :
    t.denom x = M.den t.dest t.read (lift (t.path.run x)) := by
  rw [denom,v,LinearMap.comp_apply,Path.lift_run]

theorem Exp.positive (t : M.Exp p) (x : M.Point p) : 0 < t.denom x := by
  rw [denom_run]
  exact M.pos _ _ _

theorem Exp.answer_run (t : M.Exp p) (x : M.Point p) :
    t.answer x = M.num t.dest t.read (lift (t.path.run x)) /
      M.den t.dest t.read (lift (t.path.run x)) := by
  rw [answer,denom_run,u,LinearMap.comp_apply,Path.lift_run]

theorem Exp.answer_before (t : M.Exp q) (u : M.Path p q) (x : M.Point p) :
    (t.before u).answer x = t.answer (u.run x) := by
  simp only [answer_run,before,Path.run_append]

theorem Exp.continuous (t : M.Exp p) : Continuous t.answer := by
  have c : Continuous (fun x : M.Point p => lift x.val) := by
    change Continuous ((lift (d:=d)) ∘ (fun x : M.Point p => x.val))
    exact Continuous.comp continuous_lift continuous_subtype_val
  exact (t.u.continuous_of_finiteDimensional.comp c).div
    (t.v.continuous_of_finiteDimensional.comp c) (fun x => (t.positive x).ne')

end Model

/-- Uniform control over a finite family, with no nonemptiness requirement. -/
theorem finite_bound {ι : Type} [Finite ι] (a : ι → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, a i ≤ C := by
  obtain ⟨c,hc⟩ := (Set.finite_range a).bddAbove
  exact ⟨max 1 c,le_max_left _ _,fun i => (hc (Set.mem_range_self i)).trans (le_max_right _ _)⟩

namespace Model
variable (M : Model P d)

/-- A single compact set of possible immediate denominators includes all
pulled-back denominators. Adding 1 covers the case of no reads. -/
theorem denominator_bounds :
    ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧ ∀ p (t : M.Exp p) (x : M.Point p),
      a ≤ t.denom x ∧ t.denom x ≤ b := by
  let D : Set ℝ := insert 1 (⋃ p, ⋃ i : M.Menu p, (M.den p i ∘ lift) '' M.X p)
  have c : IsCompact D := by
    apply IsCompact.insert
    exact isCompact_iUnion fun p => isCompact_iUnion fun i =>
      (M.compact p).image ((M.den p i).continuous_of_finiteDimensional.comp continuous_lift)
  have one : (1 : ℝ) ∈ D := Set.mem_insert _ _
  have pos : ∀ z ∈ D, 0 < z := by
    rintro z (hz|hz)
    · rw [hz]; exact zero_lt_one
    · obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hz
      obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hp
      exact M.pos p i ⟨x,hx⟩
  obtain ⟨a,ha,lo⟩ := c.exists_isMinOn ⟨_,one⟩ continuousOn_id
  obtain ⟨b,_,hi⟩ := c.exists_isMaxOn ⟨_,one⟩ continuousOn_id
  refine ⟨a,b,pos a ha,hi one,fun p t x => ?_⟩
  have mem : t.denom x ∈ D := by
    rw [Exp.denom_run]
    exact Or.inr (Set.mem_iUnion.mpr ⟨t.dest,Set.mem_iUnion.mpr
      ⟨t.read,_,(t.path.run x).property,rfl⟩⟩)
  exact ⟨lo mem,hi mem⟩
end Model

/-- The alternating bilinear cross product of a numerator and denominator. -/
def wedge (u v : Row d) : Form d :=
  LinearMap.mk₂ ℝ (fun x y => u x * v y - v x * u y)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)

def skew (d : ℕ) : Submodule ℝ (Form d) where
  carrier := {B | ∀ x y, B x y = -(B y x)}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro B C h g x y
    simp only [LinearMap.add_apply,h x y,g x y,neg_add]
  smul_mem' := by
    intro a B h x y
    simp only [LinearMap.smul_apply,h x y,smul_neg]

theorem wedge_skew (u v : Row d) : wedge u v ∈ skew d := by
  intro x y
  change u x * v y - v x * u y = -(u y * v x - v y * u x)
  ring

abbrev Triangle (d : ℕ) := Σ i : Fin (d+1), Fin i.val

def triangle : skew d →ₗ[ℝ] (Triangle d → ℝ) where
  toFun B ij := B.val (Pi.basisFun ℝ _ ij.1) (Pi.basisFun ℝ _ ⟨ij.2,by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem triangle_zero (B : skew d) (e : triangle B = 0) : B = 0 := by
  apply Subtype.ext
  apply (Pi.basisFun ℝ _).ext
  intro i
  apply (Pi.basisFun ℝ _).ext
  intro j
  let b := Pi.basisFun ℝ (Fin (d+1))
  change B.val (b i) (b j) = 0
  rcases lt_trichotomy i j with a|rfl|a
  · rw [B.property (b i) (b j),neg_eq_zero]
    exact congrFun e ⟨j,⟨i.val,a⟩⟩
  · linarith [B.property (b i) (b i)]
  · exact congrFun e ⟨i,⟨j.val,a⟩⟩

theorem triangle_inj : Function.Injective (triangle (d:=d)) := by
  intro B C h
  exact sub_eq_zero.mp (triangle_zero (B-C) ((map_sub (triangle (d:=d)) B C).trans (sub_eq_zero.mpr h)))

theorem skew_dim : Module.finrank ℝ (skew d) ≤ (d+1).choose 2 := by
  have h := LinearMap.finrank_le_finrank_of_injective (triangle_inj (d:=d))
  rw [Module.finrank_pi,Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  rw [Nat.choose_two_right,← Finset.sum_range_id]
  exact h.trans_eq (Fin.sum_univ_eq_sum_range (fun i => i) (d+1))

def pull (a : H d →ₗ[ℝ] H d) : Form d →ₗ[ℝ] Form d where
  toFun B := B.compl₁₂ a a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Model
variable {M : Model P d} {p q : Fin P}

def Exp.form (t : M.Exp p) : Form d := wedge t.u t.v

theorem Exp.before_form (t : M.Exp q) (e : M.Edge p q) :
    (Exp.mk t.dest (.cons e t.path) t.read).form = pull (M.matrix e) t.form := rfl

variable (M)

/-- The least backward-closed family of subspaces containing the
immediate read forms. Its generators retain their full legal paths. -/
def field (p : Fin P) := Submodule.span ℝ (Set.range (Exp.form (M:=M) (p:=p)))

theorem field_skew (p : Fin P) : M.field p ≤ skew d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,rfl⟩
  exact wedge_skew t.u t.v

theorem field_dim (p : Fin P) : Module.finrank ℝ (M.field p) ≤ (d+1).choose 2 :=
  (Submodule.finrank_mono (M.field_skew p)).trans skew_dim

theorem immediate (p : Fin P) (j : M.Menu p) :
    wedge (M.num p j) (M.den p j) ∈ M.field p :=
  Submodule.subset_span ⟨⟨p,.nil p,j⟩,rfl⟩

theorem backward (e : M.Edge p q) :
    (M.field q).map (pull (M.matrix e)) ≤ M.field p := by
  rw [field,Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨t.dest,.cons e t.path,t.read⟩,t.before_form e⟩

theorem least (V : Fin P → Submodule ℝ (Form d))
    (base : ∀ p j, wedge (M.num p j) (M.den p j) ∈ V p)
    (step : ∀ p q (e : M.Edge p q), (V q).map (pull (M.matrix e)) ≤ V p) :
    ∀ p, M.field p ≤ V p := by
  intro p
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨q,v,j⟩,rfl⟩
  induction v with
  | nil => exact base _ j
  | cons e v ih => exact step _ _ e ⟨_,ih j,rfl⟩

end Model
end
end SSM.FutureTests
#print axioms SSM.FutureTests.Model.denominator_bounds
#print axioms SSM.FutureTests.Model.field_dim
#print axioms SSM.FutureTests.Model.backward
#print axioms SSM.FutureTests.Model.least
