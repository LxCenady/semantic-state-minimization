import TwoScaleDetour

/-! Realize every rational direction of the normalized reward space.
The multiplier clears denominators *once*, before the context depth varies.
Only a finite common-past relation is transported between depths. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

variable [Nonempty A] [Fintype Q]

theorem same_gain {j : ℕ} {p t : Q} (rel : SamePast M j p t) (a : A) :
    gain M p a - gain M t a ∈ attainable M j := by
  obtain ⟨B,h⟩ := Finite.exists_le (fun x : Q × Q => (link M x.1 x.2).length)
  have bound (p t : Q) : (link M p t).length ≤ B := h (p,t)
  apply actual_le M
  refine ⟨(4*B+6)+(4*B+6),?_⟩
  intro l e
  rw [e] at rel
  obtain ⟨s,u,v,hs,hu,hv⟩ := rel
  have r := aligned_add M (detour M bound u hs hu a)
    (aligned_neg M (detour M bound v hs hv a))
  rw [← sub_eq_add_neg,add_sub_add_right_eq_sub] at r
  exact r

theorem block_gain {j : ℕ} {p t : Q} (rel : Past.Block M.step j p t) (a : A) :
    gain M p a - gain M t a ∈ attainable M j := by
  induction rel with
  | refl p => rw [sub_self]; exact zero_mem _
  | flip h ih => simpa only [neg_sub] using (attainable M j).neg_mem ih
  | join h h' ih ih' => simpa only [sub_add_sub_cancel] using (attainable M j).add_mem ih ih'
  | word s hs p t => exact same_gain M ⟨s,p,t,hs,run_fold _ _ _,run_fold _ _ _⟩ a

def insertPay : Vec d →ₗ[ℚ] (ℕ → Charge A d) where
  toFun v := fun _ => (v,0)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp

def potMap : (Q → ℚ) →ₗ[ℚ] (ℕ → Charge A d) :=
  Fintype.linearCombination ℚ (fun p l => potential M l p)

theorem edge_gain (j : ℕ) (e : Edge M.step j) :
    insertPay (A:=A) (diff M.step j (pay M) e) -
      potMap M (boundary M.step j e) ∈ attainable M j := by
  obtain ⟨⟨⟨p,t⟩,rel⟩,a⟩ := e
  convert block_gain M rel a using 1
  simp only [potMap,boundary,map_sub,single_lc,diff]
  funext l
  change ((pay M p a,0) - (pay M t a,0)) -
    (potential M l p - potential M l t -
    (potential M l (M.step p a) - potential M l (M.step t a))) = gain M p a l - gain M t a l
  unfold gain
  abel

variable [Fintype A]

theorem realizable (z : Q → Vec d) (norm : Normal M.step (pay M) z)
    (j : ℕ) (v : Vec d) (mem : v ∈ V M z j) :
    (fun _ => (v,0)) ∈ attainable M j := by
  rw [V,certificate_space M.step (connected M) j (pay M) z norm] at mem
  obtain ⟨c,hc,rfl⟩ := Submodule.mem_map.mp mem
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hc
  have h := (attainable M j).sum_mem (t:=Finset.univ)
    (fun e _ => (attainable M j).smul_mem (c e) (edge_gain M j e))
  simp only [smul_sub,Finset.sum_sub_distrib,← map_smul,← map_sum,hc,map_zero,sub_zero] at h
  rw [Fintype.linearCombination_apply]
  exact h

theorem slow (z : Q → Vec d) (norm : Normal M.step (pay M) z) :
    ∀ j, ∀ v ∈ V M z j, Slow M j v :=
  fun j v hv => to_slow M (realizable M z norm j v hv)

end
end SSM.TwoScale

#print axioms SSM.TwoScale.slow
