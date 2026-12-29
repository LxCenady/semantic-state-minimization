import TwoScaleComputeReach

/-! The fast rank via one bounded route per ordered pair. The rank
formula holds for every consistent choice of roots and simple routes. -/
namespace SSM.TwoScale.Compute
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


variable (s : Q → A → Q)

def component (p : Q) : Set Q := {t | Reach s p t ∧ Reach s t p}

theorem same_component {p t : Q} (h : t ∈ component s p) :
    component s p = component s t := by
  ext x
  exact ⟨fun e => ⟨through s h.2 e.1,through s e.2 h.1⟩,
    fun e => ⟨through s h.1 e.1,through s e.2 h.2⟩⟩

structure Routes [Fintype Q] where
  root : Q → Q
  route : Q → List A
  same : ∀ p t, t ∈ component s p → root p = root t
  out : ∀ p, run s (root p) (route p) = p
  back : ∀ p, Reach s p (root p)
  short : ∀ p, (route p).length < Fintype.card Q

theorem routes_exist [Fintype Q] : Nonempty (Routes s) := by
  have ne (p : Q) : (component s p).Nonempty := ⟨p,here _ _,here _ _⟩
  let root := fun p => (ne p).choose
  have h (p) : root p ∈ component s p := (ne p).choose_spec
  choose route out short _simple using fun p => simple_route s (h p).2
  refine ⟨⟨root,route,?_,out,fun p => (h p).1,short⟩⟩
  intro p t e
  exact congrArg (fun x : {S : Set Q // S.Nonempty} => x.prop.choose)
    (show (⟨component s p,ne p⟩ : {S : Set Q // S.Nonempty}) =
      ⟨component s t,ne t⟩ from Subtype.ext (same_component s e))

variable (M : System Q A (Fin d))

abbrev graph := pairStep M.step

def reward (p : Q × Q) (w : List A) := val M p.1 w - val M p.2 w

theorem reward_append (p : Q × Q) (u v : List A) :
    reward M p (u++v) = reward M p u + reward M (run (graph M) p u) v := by
  simp only [reward,graph,System.pair_run,val_append]
  abel

abbrev Internal := {e : (Q × Q) × A // Reach (graph M) (graph M e.1 e.2) e.1}

variable [Fintype Q] (R : Routes (graph M))

def potential (p : Q × Q) := reward M (R.root p) (R.route p)

def discrepancy (e : Internal M) : Vec d :=
  potential M R e.val.1 + reward M e.val.1 [e.val.2] -
    potential M R (graph M e.val.1 e.val.2)

/-- Add a common return to the component root. -/
theorem discrepancy_mem (e : Internal M) :
    discrepancy M R e ∈ D M.step M.weight := by
  rcases e with ⟨⟨p,a⟩,inside⟩
  let t := graph M p a
  have same : R.root p = R.root t := R.same _ _ ⟨⟨[a],rfl⟩,inside⟩
  obtain ⟨w,ret⟩ := R.back t
  have c : run (graph M) (R.root p) (R.route p ++ [a] ++ w) = R.root p := by
    rw [run_append,run_append,R.out,same]
    exact ret
  have c' : run (graph M) (R.root t) (R.route t ++ w) = R.root t := by
    rw [run_append,R.out,ret]
  have h (u v) (cl : run (graph M) u v = u) : reward M u v ∈ D M.step M.weight :=
    Submodule.subset_span ⟨u,v,cl,rfl⟩
  have eq : potential M R p + reward M p [a] - potential M R t =
      reward M (R.root p) (R.route p ++ [a] ++ w) -
        reward M (R.root t) (R.route t ++ w) := by
    rw [reward_append,reward_append,reward_append,run_append,R.out,R.out]
    exact (add_sub_add_right_eq_sub _ _ (reward M t w)).symm
  change potential M R p + reward M p [a] - potential M R t ∈ _
  rw [eq]
  exact Submodule.sub_mem _ (h _ _ c) (h _ _ c')

/-- Every edge on a path admitting a return lies in its SCC. -/
theorem telescope (p : Q × Q) (w : List A)
    (ret : Reach (graph M) (run (graph M) p w) p) :
    potential M R p + reward M p w - potential M R (run (graph M) p w) ∈
      Submodule.span ℚ (Set.range (discrepancy M R)) := by
  let H := Submodule.span ℚ (Set.range (discrepancy M R))
  induction w generalizing p with
  | nil => simp [reward,val,path,run]
  | cons a w ih =>
    let t := graph M p a
    have inside : Reach (graph M) t p :=
      through (graph M) (t:=run (graph M) t w) ⟨w,rfl⟩ ret
    have step : potential M R p + reward M p [a] - potential M R t ∈ H :=
      Submodule.subset_span ⟨⟨(p,a),inside⟩,rfl⟩
    have tail := ih t (through (graph M) ret ⟨[a],rfl⟩)
    rw [show reward M p (a::w) = reward M p [a] + reward M t w from reward_append M p [a] w]
    change _ - potential M R (run (graph M) t w) ∈ H
    convert H.add_mem step tail using 1
    abel

theorem cycle_span : D M.step M.weight = Submodule.span ℚ (Set.range (discrepancy M R)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,w,cl,rfl⟩
    change run (graph M) p w = p at cl
    have e := telescope M R p w (by rw [cl]; exact here _ _)
    rw [cl,add_sub_cancel_left] at e
    exact e
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact discrepancy_mem M R e

def fastMatrix : Matrix (Internal M) (Fin d) ℚ := Matrix.of (discrepancy M R)

variable [Fintype A]

theorem h_formula : h M = (fastMatrix M R).rank := by
  rw [h,cycle_span M R,Matrix.rank_eq_finrank_span_row]
  rfl

theorem internal_size : Fintype.card (Internal M) ≤ Fintype.card Q ^ 2 * Fintype.card A := by
  simpa only [Fintype.card_prod,sq] using
    (Fintype.card_subtype_le (fun e : (Q × Q) × A => Reach (graph M) (graph M e.1 e.2) e.1))

end
end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.routes_exist
#print axioms SSM.TwoScale.Compute.h_formula
