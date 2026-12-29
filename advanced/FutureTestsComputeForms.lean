import FutureTestsComputeGraph

/-! Interpretation in the original real model. Strict triangular keys
encode exact ambient skew forms. No test of equality on X is used. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}

open Graph
noncomputable section
open scoped Classical

abbrev basis (d : ℕ) := Pi.basisFun ℝ (Fin (d+1))

/-- Finite numberings of the actual public transitions and menu items.
Parallel or repeated descriptions are harmless. -/
structure Realizes (G : Graph P d) (M : Model P d) where
  edge : ∀ p q, Fin (G.edges p q) → M.Edge p q
  read : ∀ p, Fin (G.menus p) → M.Menu p
  edges : ∀ p q, Function.Surjective (edge p q)
  reads : ∀ p, Function.Surjective (read p)
  matrix : ∀ p q a j i,
    M.matrix (edge p q a) (basis d i) j = (G.matrix p q a j i : ℝ)
  num : ∀ p j i, M.num p (read p j) (basis d i) = (G.numerator p j i : ℝ)
  den : ∀ p j i, M.den p (read p j) (basis d i) = (G.denominator p j i : ℝ)

def observe (d : ℕ) : Form d →ₗ[ℝ] (Triangle d → ℝ) where
  toFun B ij := B (basis d ij.1) (basis d ⟨ij.2,by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem observe_inj {B C : Form d} (hb : B ∈ skew d) (hc : C ∈ skew d)
    (h : observe d B = observe d C) : B = C := by
  have eq : (⟨B,hb⟩ : skew d) = ⟨C,hc⟩ := triangle_inj h
  exact congrArg Subtype.val eq

def extend (v : Key d) : Triangle d → ℝ := fun i => v i

theorem extend_mem (U : Submodule ℝ (Triangle d → ℝ)) {S : Set (Key d)}
    (h : ∀ x ∈ S, extend x ∈ U) (x : Key d) (hx : x ∈ Submodule.span ℚ S) :
    extend x ∈ U := by
  induction hx using Submodule.span_induction with
  | mem _ hm => exact h _ hm
  | zero => simp [show extend (0 : Key d) = 0 by ext; simp [extend]]
  | add a b _ _ ha hb =>
    rw [show extend (a+b) = extend a + extend b by ext; simp [extend]]
    exact U.add_mem ha hb
  | smul c a _ ha =>
    rw [show extend (c • a) = (c:ℝ) • extend a by ext; simp [extend]]
    exact U.smul_mem _ ha

theorem row_expand (u : Row d) (x : H d) :
    u x = ∑ i, u (basis d i) * x i := by
  have h := congrArg u ((basis d).sum_repr x)
  rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,mul_comm]; rfl)

namespace Realizes
variable {G : Graph P d} {M : Model P d} (R : Realizes G M) {p q : Fin P}

def actual : {p : Fin P} → G.Probe p → M.Exp p
  | p,.now _ j => ⟨p,.nil _,R.read p j⟩
  | p,@Probe.pre _ _ _ _ q a t =>
    ⟨(actual t).dest,.cons (R.edge p q a) (actual t).path,(actual t).read⟩

theorem actual_len (t : G.Probe p) : (R.actual t).path.len = t.len := by
  induction t with
  | now => rfl
  | pre _ _ ih => simp only [actual,Model.Path.len,Probe.len,ih]

def linear (t : G.Probe p) (b : Bool) := if b then (R.actual t).u else (R.actual t).v

theorem linear_pre (a : Fin (G.edges p q)) (t : G.Probe q) (b : Bool) :
    R.linear (Probe.pre a t) b = (R.linear t b).comp (M.matrix (R.edge p q a)) := by
  cases b <;> rfl

theorem row_exact (t : G.Probe p) (b : Bool) (i : Fin (d+1)) :
    R.linear t b (basis d i) = ((t.row b)[i.val] : ℝ) := by
  induction t generalizing i with
  | now p j =>
    cases b
    · simp only [Probe.row,Vector.getElem_ofFn]
      exact R.den p j i
    · simp only [Probe.row,Vector.getElem_ofFn]
      exact R.num p j i
  | @pre p q a t ih =>
    rw [linear_pre,LinearMap.comp_apply,row_expand]
    simp only [Probe.row,Vector.getElem_ofFn,Rat.cast_sum,Rat.cast_mul,ih,R.matrix]

theorem key_exact (t : G.Probe p) :
    observe d (R.actual t).form = extend t.key := by
  funext ij
  rcases ij with ⟨i,j⟩
  let k : Fin (d+1) := ⟨j,by omega⟩
  change R.linear t true (basis d i) * R.linear t false (basis d k) -
    R.linear t false (basis d i) * R.linear t true (basis d k) = _
  simp only [row_exact,extend,Probe.key,Rat.cast_sub,Rat.cast_mul,k]

def span (l : List (G.Probe p)) :=
  Submodule.span ℝ ((fun t => (R.actual t).form) '' {t | t ∈ l})

theorem mem {t : G.Probe p} {l : List (G.Probe p)} (h : t ∈ l) :
    (R.actual t).form ∈ R.span l := Submodule.subset_span ⟨_,h,rfl⟩

theorem inside (l : List (G.Probe p)) : R.span l ≤ M.field p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,_,rfl⟩
  exact Submodule.subset_span ⟨R.actual t,rfl⟩

theorem kept (l : List (G.Probe p)) {t : G.Probe p} (h : t ∈ l) :
    (R.actual t).form ∈ R.span (keep Probe.key l) := by
  let L := keep Probe.key l
  let U := (R.span L).map (observe d)
  have ok : observe d (R.actual t).form ∈ U := by
    rw [R.key_exact]
    apply extend_mem U _ t.key (keep_contains _ _ h)
    rintro _ ⟨v,hv,rfl⟩
    exact Submodule.mem_map.mpr ⟨_,R.mem hv,R.key_exact v⟩
  obtain ⟨x,hx,eq⟩ := Submodule.mem_map.mp ok
  have e := observe_inj (M.field_skew p (R.inside _ hx)) (wedge_skew _ _) eq
  rw [e] at hx
  exact hx

end Realizes
end
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.Realizes.kept
