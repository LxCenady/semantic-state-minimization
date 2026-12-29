import TwoScaleComputeMinors

/-! Exact rank by bounded pivot scans. Each update is materialized on
the entire list of cells before the next round. -/
namespace SSM.TwoScale.Compute
open scoped BigOperators
variable {I J : Type}

theorem rank_drop [Fintype I] [Fintype J] (X : Matrix I J ℚ) {p : I} {q : J}
    (hp : X p q ≠ 0) : X.rank = (clear X p q).rank + 1 := by
  let Y := clear X p q
  let P := Submodule.span ℚ (Set.range X.row)
  let H := Submodule.span ℚ (Set.range Y.row)
  let S := Submodule.span ℚ {X.row p}
  have row (i : I) : Y.row i = X.row i - (X i q / X p q) • X.row p := rfl
  have span : H ⊔ S = P := by
    apply le_antisymm
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        rw [row]
        exact P.sub_mem (Submodule.subset_span ⟨i,rfl⟩)
          (P.smul_mem _ (Submodule.subset_span ⟨p,rfl⟩))
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨p,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have mem : Y.row i + (X i q / X p q) • X.row p ∈ H ⊔ S :=
        Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩))
          (Submodule.mem_sup_right (S.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))))
      rwa [row,sub_add_cancel] at mem
  have vanish : H ≤ LinearMap.ker (LinearMap.proj q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change X i q - X i q / X p q * X p q = 0
    rw [div_mul_cancel₀ _ hp,sub_self]
  have disj : Disjoint H S :=
    Submodule.disjoint_span_singleton.mpr fun h => (hp (vanish h)).elim
  have nz : X.row p ≠ 0 := fun e => hp (congrFun e q)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq H S
  rw [span,disj.eq_bot,show Module.finrank ℚ S = 1 from finrank_span_singleton nz] at eq
  simp only [finrank_bot,add_zero] at eq
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
  exact eq

variable [DecidableEq I] [DecidableEq J] (cells : List (I × J))

def save (X : Matrix I J ℚ) : Matrix I J ℚ :=
  let tab := cells.map fun e => (e,X e.1 e.2)
  Matrix.of fun i j => (tab.lookup (i,j)).getD 0

theorem save_eq (full : ∀ e, e ∈ cells) (X : Matrix I J ℚ) : save cells X = X := by
  ext i j
  simp only [save,Matrix.of_apply,List.lookup_graph (fun e : I × J => X e.1 e.2) (full (i,j))]
  rfl

def round (t : ℕ × Matrix I J ℚ) : ℕ × Matrix I J ℚ :=
  match cells.find? (fun e => decide (t.2 e.1 e.2 ≠ 0)) with
  | none => t
  | some e => (t.1+1,save cells (clear t.2 e.1 e.2))

def rounds (X : Matrix I J ℚ) : ℕ → ℕ × Matrix I J ℚ
  | 0 => (0,X)
  | n+1 => round cells (rounds X n)

variable [Fintype I] [Fintype J]

theorem round_spec (full : ∀ e, e ∈ cells) (t : ℕ × Matrix I J ℚ) :
    let u := round cells t
    t.1 + t.2.rank = u.1 + u.2.rank ∧ u.2.rank = t.2.rank - 1 ∧
    ∀ W D, Controlled W t.1 D t.2 → ∃ D', Controlled W u.1 D' u.2 := by
  unfold round
  split
  · rename_i eq
    have z : t.2 = 0 := by
      ext i j
      exact not_not.mp fun h => List.find?_eq_none.mp eq (i,j) (full _) (decide_eq_true h)
    refine ⟨rfl,?_,fun _ D h => ⟨D,h⟩⟩
    dsimp only
    rw [z,Matrix.rank_zero,Nat.zero_sub]
  · rename_i e eq
    have hs := List.find?_some eq
    have hp : t.2 e.1 e.2 ≠ 0 := of_decide_eq_true hs
    dsimp only
    rw [save_eq cells full]
    refine ⟨?_,?_,fun _ _ h => ⟨_,controlled_step h hp⟩⟩ <;>
      have h := rank_drop t.2 hp <;> omega

theorem rounds_rank (full : ∀ e, e ∈ cells) (X : Matrix I J ℚ) (n : ℕ) :
    (rounds cells X n).1 + (rounds cells X n).2.rank = X.rank ∧
      (rounds cells X n).2.rank = X.rank - n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds]
    obtain ⟨a,b,_⟩ := round_spec cells full (rounds cells X n)
    exact ⟨a.symm.trans ih.1,by rw [b,ih.2,Nat.sub_sub]⟩

theorem rank_exact (full : ∀ e, e ∈ cells) (X : Matrix I J ℚ) :
    (rounds cells X (Fintype.card J)).1 = X.rank := by
  obtain ⟨a,b⟩ := rounds_rank cells full X (Fintype.card J)
  rwa [b,Nat.sub_eq_zero_of_le X.rank_le_card_width,add_zero] at a

theorem rounds_bound (full : ∀ e, e ∈ cells) {X : Matrix I J ℚ} {W : ℕ}
    (h : ∀ i j, Small W (X i j)) (n : ℕ) :
    ∃ D, Controlled W (rounds cells X n).1 D (rounds cells X n).2 := by
  induction n with
  | zero => exact ⟨1,controlled_start h⟩
  | succ n ih =>
    obtain ⟨D,hD⟩ := ih
    exact (round_spec cells full _).2.2 W D hD

end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.rank_exact
#print axioms SSM.TwoScale.Compute.rounds_bound
