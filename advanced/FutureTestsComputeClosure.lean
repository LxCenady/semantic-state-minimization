import FutureTestsComputeForms

/-! Bounded closure in the full ambient forms, followed by an optional
mathematical thinning on the actual domains. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}

open Graph
noncomputable section
open scoped Classical

namespace Realizes
variable {G : Graph P d} {M : Model P d} (R : Realizes G M) {p q : Fin P}

def level (n : ℕ) (p : Fin P) := R.span (G.batch n p)

theorem monotone (p : Fin P) : Monotone (fun n => R.level n p) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  rw [level,Graph.batch_succ]
  exact R.kept _ ((G.mem_candidates _ t).mpr (.inr (.inr ht)))

theorem base (n : ℕ) (p : Fin P) (j : M.Menu p) :
    wedge (M.num p j) (M.den p j) ∈ R.level (n+1) p := by
  obtain ⟨k,rfl⟩ := R.reads p j
  rw [level,Graph.batch_succ]
  exact R.kept _ ((G.mem_candidates _ (.now p k)).mpr (.inl ⟨k,rfl⟩))

theorem step (n : ℕ) (e : M.Edge p q) :
    (R.level n q).map (pull (M.matrix e)) ≤ R.level (n+1) p := by
  obtain ⟨a,rfl⟩ := R.edges p q e
  rw [level,level,Graph.batch_succ,span,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  exact R.kept _ ((G.mem_candidates _ (.pre a t)).mpr (.inr (.inl ⟨q,a,t,ht,rfl⟩)))

def size (n : ℕ) := ∑ p, Module.finrank ℝ (R.level n p)

theorem size_bound (n : ℕ) : R.size n ≤ limit P d := by
  have h (p) : Module.finrank ℝ (R.level n p) ≤ (d+1).choose 2 :=
    (Submodule.finrank_mono (R.inside _)).trans (M.field_dim p)
  exact (Finset.sum_le_sum (fun p _ => h p)).trans_eq (by simp [limit])

theorem stable : ∃ n ≤ limit P d, ∀ p, R.level n p = R.level (n+1) p := by
  have e : ∃ n ≤ limit P d, R.size n = R.size (n+1) := by
    by_contra! bad
    have grow (n) (hn : n ≤ limit P d) : R.size n < R.size (n+1) :=
      lt_of_le_of_ne (Finset.sum_le_sum fun p _ =>
        Submodule.finrank_mono (R.monotone p (Nat.le_succ n))) (bad n hn)
    have low (k : ℕ) (hk : k ≤ limit P d + 1) : k ≤ R.size k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact lt_of_le_of_lt (ih (by omega)) (grow k (by omega))
    exact Nat.not_succ_le_self _ ((low _ le_rfl).trans (R.size_bound _))
  obtain ⟨n,hn,h⟩ := e
  refine ⟨n,hn,fun p => Submodule.eq_of_le_of_finrank_le (R.monotone p (Nat.le_succ _)) ?_⟩
  have eq := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) fun p _ =>
    Submodule.finrank_mono (R.monotone p (Nat.le_succ n))).mp h
  exact (eq p (Finset.mem_univ _)).ge

theorem closed (p : Fin P) : R.span (G.select p) = M.field p := by
  obtain ⟨n,hn,eq⟩ := R.stable
  have sat := M.least (R.level n) (fun q j => by rw [eq q]; exact R.base n q j)
    (fun u v e => by rw [eq u]; exact R.step n e)
  exact le_antisymm (R.inside _) ((sat p).trans (R.monotone p hn))

abbrev Index (G : Graph P d) (p : Fin P) := Fin (G.select p).length

def output (p : Fin P) (i : Index G p) := R.actual ((G.select p).get i)

def sig (p : Fin P) (x : M.Point p) : Index G p → ℝ :=
  fun i => (R.output p i).answer x

theorem output_span (p : Fin P) :
    Submodule.span ℝ (Set.range (Model.Exp.cross ∘ R.output p)) =
      Submodule.span ℝ (Set.range (Model.Exp.cross (M:=M) (p:=p))) := by
  let U := Submodule.span ℝ (Set.range (Model.Exp.asForm ∘ R.output p))
  let f := (M.field p).subtype
  have full : U.map f = M.field p := by
    refine Eq.trans ?_ (R.closed p)
    unfold U
    rw [Submodule.map_span,span]
    congr 1
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have mem : t.form ∈ U.map f := by rw [full]; exact t.asForm.prop
  obtain ⟨a,ha,eq⟩ := Submodule.mem_map.mp mem
  have e : a = t.asForm := Subtype.ext eq
  have hm : t.cross ∈ U.map (M.restrict p) := Submodule.mem_map.mpr ⟨a,ha,by rw [e]; rfl⟩
  unfold U at hm
  rw [Submodule.map_span,← Set.range_comp] at hm
  exact hm

/-- Only this analytic step is allowed to inspect the real domains.
It chooses a subset of the computed experiments, with no new paths. -/
theorem subset_basis (p : Fin P) :
    ∃ T : M.Tests p, ∀ i, ∃ j, T.test i = R.output p j := by
  obtain ⟨I,a,_,sp,ind⟩ := exists_linearIndependent' ℝ (Model.Exp.cross ∘ R.output p)
  letI := (Model.count_aux (a:=R.output p ∘ a) ind).1
  exact ⟨⟨I,Fintype.ofFinite I,R.output p ∘ a,ind,sp.trans (R.output_span p)⟩,
    fun i => ⟨a i,rfl⟩⟩

theorem determines (p : Fin P) (x y : M.Point p) (h : R.sig p x = R.sig p y)
    (t : M.Exp p) : t.answer x = t.answer y := by
  obtain ⟨T,sub⟩ := R.subset_basis p
  apply T.determines x y _ t
  funext i
  obtain ⟨j,e⟩ := sub i
  rw [Model.Tests.sig,Model.Tests.sig,e]
  exact congrFun h j

theorem effective :
    (∑ p, (G.select p).length) ≤ limit P d ∧
    (∀ p i, (R.output p i).path.len < limit P d) ∧
    (∀ p, R.span (G.select p) = M.field p) ∧
    ∀ p (x y : M.Point p), R.sig p x = R.sig p y → ∀ t : M.Exp p, t.answer x = t.answer y := by
  refine ⟨G.output_count,?_,R.closed,R.determines⟩
  intro p i
  rw [output,actual_len]
  exact G.short _ _ (List.get_mem _ i)

end Realizes
end
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.Realizes.effective
