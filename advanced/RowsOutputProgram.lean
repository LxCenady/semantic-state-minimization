import RowsOutputMaximal

/-! The exact projections in the value and decision cases of Theorem 6.
The reference is optional. With none use maximal scores, with some r
subtract the score of the fixed maximal dictionary r. -/
namespace SSM.Rows
noncomputable section
open scoped Classical
open SSM.Window
variable {I A Q T : Type} {L : ℕ}

namespace Controller

def difference (c : Controller A Q) (b : Controller A T) : Controller A (Q × T) where
  start := (c.start,b.start)
  step s a := (c.step s.1 a,b.step s.2 a)
  increment s a := c.increment s.1 a - b.increment s.2 a

theorem diff_tracks {c : Controller A Q} {b : Controller A T} {f g : List A → ℤ}
    (hc : c.Tracks f) (hb : b.Tracks g) :
    (c.difference b).Tracks (fun x => f x-g x) := by
  have state (w : List A) : (c.difference b).state w = (c.state w,b.state w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih => rw [push,ih,push,push]; rfl
  refine ⟨by simp [hc.1,hb.1],?_⟩
  intro x a
  simp only [state,hc.2,hb.2]
  simp only [difference]
  ring

end Controller

namespace Menu
variable [Fintype I] (d : I → Dictionary A L)

abbrev Reference := Option (maxima d)

def projection (r : Reference d) : (I → ℚ) →ₗ[ℚ] (maxima d → ℚ) :=
  LinearMap.pi fun i => match r with
    | none => LinearMap.proj i.val
    | some j => (LinearMap.proj i.val : (I → ℚ) →ₗ[ℚ] ℚ) - (LinearMap.proj j.val : (I → ℚ) →ₗ[ℚ] ℚ)

def selected (r : Reference d) := projection d r ∘ profile d

def projectZ (r : Reference d) (f : I → ℤ) (i : maxima d) : ℤ :=
  match r with
  | none => f i.val
  | some j => f i.val - f j.val

theorem selected_zero (r : Reference d) : selected d r [] = 0 := by
  simp [selected,profile_zero]

theorem selected_score (r : Reference d) (w : Stream A) (i : maxima d) :
    score (selected d r) (rows w) i = (projectZ d r (values d w) i:ℚ) := by
  unfold values
  generalize rows w = xs
  induction xs with
  | nil => cases r <;> simp [score,projectZ]
  | cons x xs ih =>
    change (selected d r x + score (selected d r) xs) i =
      (projectZ d r (fun j => (d j).savings x+score (d j).savings xs) i:ℚ)
    rw [Pi.add_apply,ih]
    cases r <;> simp [selected,projection,profile,projectZ]
    ring

theorem selected_rank (r : Reference d) (K : ℕ) :
    rho (selected d r) K ≤ Fintype.card (maxima d) := by
  simpa [rho] using (tailSpace (selected d r) K).finrank_le

variable [Fintype A]

def valueProgram : Program A (maxima d) (2*L+1) where
  Q i := (d i.val).State
  finite _ := inferInstance
  c i := (d i.val).machine
  f x i := (d i.val).savings x
  tracks i := (d i.val).tracks
  defect i x y := ((d i.val).defect x y).trans (by omega)
  bound i w := by
    rw [Dictionary.savings,abs_of_nonneg (Int.ofNat_nonneg _)]
    have b := (d i.val).best_bound w
    exact_mod_cast (show (d i.val).best w ≤ (2*L+1)*w.length by rw [Nat.succ_mul]; omega)

def decisionProgram (ref : maxima d) : Program A (maxima d) (2*L+1) where
  Q i := (d i.val).State × (d ref.val).State
  finite _ := inferInstance
  c i := (d i.val).machine.difference (d ref.val).machine
  f x i := (d i.val).savings x - (d ref.val).savings x
  tracks i := Controller.diff_tracks (d i.val).tracks (d ref.val).tracks
  defect i x y := by
    have h := abs_le.mp ((d i.val).defect x y)
    have g := abs_le.mp ((d ref.val).defect x y)
    rw [abs_le]
    push_cast
    constructor <;> linarith
  bound i w := by
    rw [Dictionary.savings,Dictionary.savings,abs_le]
    have b := (d i.val).best_bound w
    have c := (d ref.val).best_bound w
    have le : (w.length:ℤ) ≤ ↑(2*L+1)*(w.length:ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left w.length (Nat.succ_pos _)
    omega

def outputProgram : Reference d → Program A (maxima d) (2*L+1)
  | none => valueProgram d
  | some j => decisionProgram d j

theorem output_target (r : Reference d) : (outputProgram d r).target = selected d r := by
  funext x i
  cases r with
  | none => rfl
  | some j =>
    change (((d i.val).savings x - (d j.val).savings x:ℤ):ℚ) =
      ((d i.val).savings x:ℚ) - ((d j.val).savings x:ℚ)
    exact Int.cast_sub _ _

end Menu
end
end SSM.Rows
#print axioms SSM.Rows.Menu.output_target
#print axioms SSM.Rows.Menu.selected_score
