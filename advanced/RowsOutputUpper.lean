import RowsOutputTasks

/-! Uniform upper bound for the three decision outputs, with ordinary
symbol/separator fold transitions. Only readout sees the pooled counts. -/
namespace SSM.Rows.Menu
noncomputable section
open scoped Classical
open SSM.Window SSM.Exposed
variable {I A Y : Type} {L : ℕ} [Fintype I] [Fintype A] [Nonempty I]
    (d : I → Dictionary A L) {r : Reference d} {legal : (I → ℤ) → Y → Prop}

abbrev Storage (r : Reference d) (N K : ℕ) := (outputProgram d r).State N K × Aux d

def upperFactor (r : Reference d) := Fintype.card (outputProgram d r).Control *
  (4*(2*L+1))^Fintype.card (maxima d) * Fintype.card (Aux d)

omit [Fintype I] [Fintype A] [Nonempty I] in
theorem program_bound {D T : Type} [Fintype D] [Fintype T] {B : ℕ}
    (g : Program A D (B+1)) (N K : ℕ) :
    Fintype.card (g.State N K × T) ≤
      Fintype.card g.Control * (4*(B+1))^Fintype.card D * Fintype.card T *
        scale N K ^ rho g.target K := by
  rw [Fintype.card_prod,Program.state_count]
  have rank : rho g.target K ≤ Fintype.card D := by
    simpa [rho] using (tailSpace g.target K).finrank_le
  have le := Nat.pow_le_pow_left (width_scale B N K) (rho g.target K)
  rw [mul_pow] at le
  calc
    _ ≤ Fintype.card g.Control *
        ((4*(B+1))^Fintype.card D * scale N K ^ rho g.target K) * Fintype.card T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) rank))))
    _ = _ := by ring

omit [Fintype I] [Fintype A] [Nonempty I] in
theorem program_nat_bound {D T : Type} [Fintype D] [Fintype T] {B : ℕ}
    (g : Program A D (B+1)) (N K : ℕ) :
    Nat.card (g.State N K × T) ≤
      Nat.card g.Control * (4*(B+1))^Nat.card D * Nat.card T *
        scale N K ^ rho g.target K := by
  simp only [Nat.card_eq_fintype_card]
  exact program_bound g N K

theorem storage_bound (r : Reference d) (N K : ℕ) :
    Fintype.card (Storage d r N K) ≤ upperFactor d r * scale N K ^ rho (selected d r) K := by
  have h := program_nat_bound (D:=↥(maxima d)) (A:=A) (T:=Aux d) (B:=2*L)
    (outputProgram d r) N K
  rw [output_target] at h
  unfold Storage upperFactor
  simp only [← Nat.card_eq_fintype_card]
  exact h

theorem control_push (x : Stream A) (a : Option A) :
    control d (x++[a]) = (system d).advance (representatives d) (control d x) a :=
  (system d).advance_correct (representatives d) x a

theorem output_upper (task : Task d r legal) (N K : ℕ) :
    ∃ (init : Storage d r N K) (step : Storage d r N K → Option A → Storage d r N K)
      (read : Storage d r N K → Table A → Y), ∀ w : Stream A, w.length ≤ N →
      legal (values d w) (read (w.foldl step init) (pooled K (rows w))) := by
  obtain ⟨s,f,g,ok⟩ := (outputProgram d r).upper N K
  rw [output_target] at ok
  let step (z : Storage d r N K) (a : Option A) :=
    (f z.1 a,(system d).advance (representatives d) z.2 a)
  have run (w : Stream A) :
      w.foldl step (s,control d []) = (w.foldl f s,control d w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [List.foldl_append,List.foldl_append,ih,control_push]
      rfl
  have decode (q : Aux d) (v : maxima d → ℚ) :
      ∃ b, ∀ w : Stream A, control d w = q → score (selected d r) (rows w) = v →
        legal (values d w) b := by
    by_cases seen : ∃ x, control d x = q ∧ score (selected d r) (rows x) = v
    · obtain ⟨x,e,h⟩ := seen
      obtain ⟨b,hw⟩ := answer d task (values d x)
      exact ⟨b,fun w l u => compatible d task (e.trans l.symm) (h.trans u.symm) b hw⟩
    · obtain ⟨b,_⟩ := answer d task (values d [])
      exact ⟨b,fun w l u => (seen ⟨w,l,u⟩).elim⟩
  choose read good using decode
  refine ⟨(s,control d []),step,fun z t => read z.2 (g z.1 t),?_⟩
  intro w hw
  rw [run]
  exact good _ _ w rfl (ok w hw).symm

theorem scaled_upper (r : Reference d) (N K : ℕ) :
    (Fintype.card (Storage d r N K):ℝ) ≤
      upperFactor d r * realScale N K ^ rho (selected d r) K := by
  have h : (Fintype.card (Storage d r N K):ℝ) ≤
      upperFactor d r * (scale N K:ℝ) ^ rho (selected d r) K := by
    exact_mod_cast storage_bound d r N K
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scale_bounds _ _).1 _) (by positivity))

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.scaled_upper
#print axioms SSM.Rows.Menu.output_upper
