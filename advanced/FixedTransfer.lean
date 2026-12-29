import AdaptiveTransfer

/-! Fixed-counter state growth on the original query, including the
controller that actually runs on it. The transferred table decoder can
use a different controller. Only the linear map has to survive transfer. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical
open SSM.Growth
variable {n k r : ℕ} {Y : Type} (f : Counts n → Y)

theorem totals_eq_run (A : Counter n k) {C : Type} (c : C)
    (u : Space k → C → Fin n → C) (w : Word n) :
    totals (LinearMap.toMatrix' A) w = (run A c u w).1 :=
  (matrix_totals A w).trans (run_total A c u w).symm

theorem rank_necessary (A : Counter n k) (ok : Online f A) :
    SSM.FixedMatrix.CompletionRankLE (compile f) (LinearMap.toMatrix' A).rank := by
  obtain ⟨C,fin,c,u,read,h⟩ := (preserves_every_map f A).mp ok
  letI : Fintype C := fin
  let e := Fintype.equivFin C
  apply valid_rank (compile f) (LinearMap.toMatrix' A) (fun w => e (run A c u w).2)
    (fun v l => read (v,e.symm l))
  intro w i
  simp only [totals_eq_run A c u w,Equiv.symm_apply_apply]
  exact congrFun (h w) i

theorem run_growth (A : Counter n k) {C : Type} [Fintype C] [DecidableEq C]
    (c : C) (u : Space k → C → Fin n → C) :
    ∃ B : ℕ, ∀ N, let d := (LinearMap.toMatrix' A).rank
                  (N+1)^d ≤ (d+1)^d * reached (run A c u) N ∧
                  reached (run A c u) N ≤ B*(N+1)^d := by
  let e := Fintype.equivFin C
  let s := configurations (LinearMap.toMatrix' A) (fun w => e (run A c u w).2)
  have eq (w : Word n) : s w = ((run A c u w).1,e (run A c u w).2) := by
    simp only [s,configurations,totals_eq_run A c u w]
  have same (N : ℕ) : reached (run A c u) N = reached s N := by
    apply le_antisymm
    · exact decoded_le N (fun z => (z.1,e.symm z.2)) (fun w _ => by simp [eq])
    · exact decoded_le N (fun z => (z.1,e z.2)) (fun w _ => (eq w).symm)
  obtain ⟨B,h⟩ := fixed_growth (LinearMap.toMatrix' A) (fun w => e (run A c u w).2)
  exact ⟨B,fun N => by dsimp only; rw [same]; exact h N⟩

/-- Every valid fixed machine, including redundant rows and a
counter-dependent controller. The lower constant is independent of it. -/
theorem fixed_lower (hr : LeastRank (compile f) r)
    (A : Counter n k) {C : Type} [Fintype C] [DecidableEq C] (c : C)
    (u : Space k → C → Fin n → C) (read : Space k × C → Y)
    (ok : ∀ w, read (run A c u w) = f (hist w)) (N : ℕ) :
    (N+1)^r ≤ (n+1)^n * reached (run A c u) N := by
  have h := hr.2 _ (rank_necessary f A ⟨C,inferInstance,c,u,read,ok⟩)
  have l := Matrix.rank_le_width (LinearMap.toMatrix' A)
  obtain ⟨_,b⟩ := run_growth A c u
  exact (Nat.pow_le_pow_right (Nat.succ_pos N) h).trans (((b N).1).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.succ_le_succ l) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) l))))

theorem fixed_attained (hr : LeastRank (compile f) r) :
    ∃ (A : Counter n r) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (c : C) (u : Space r → C → Fin n → C) (read : Space r × C → Y) (B : ℕ),
      (LinearMap.toMatrix' A).rank = r ∧
      (∀ w, read (run A c u w) = f (hist w)) ∧
      ∀ N, reached (run A c u) N ≤ B*(N+1)^r := by
  obtain ⟨A,ok⟩ := (width_iff_completion f r).mpr hr.1
  have eq := Nat.le_antisymm (Matrix.rank_le_height (LinearMap.toMatrix' A))
    (hr.2 _ (rank_necessary f A ok))
  obtain ⟨C,fin,c,u,read,h⟩ := ok
  letI : Fintype C := fin
  obtain ⟨B,hb⟩ := run_growth A c u
  exact ⟨A,C,fin,inferInstance,c,u,read,B,eq,h,fun N => by simpa only [eq] using (hb N).2⟩

end
end SSM.Semantic
#print axioms SSM.Semantic.fixed_lower
#print axioms SSM.Semantic.fixed_attained
