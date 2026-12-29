import RowsRank
import RowsController

/-! A scalar machine's endpoint difference is a finite-state output. The
menu of machines is combined by disjoint union for the rank computation. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
open scoped Classical
variable {A Q I E : Type} {L : ℕ}

namespace Controller
variable (c : Controller A Q)

abbrev Pair (Q : Type) := Q × Option Q
abbrev Trace (A Q : Type) := Pair Q × Option (Pair Q × A)

def mark (w : List A) : Pair Q :=
  (c.state w,if w = [] then none else some (c.state w.tail))

def move (s : Pair Q) (a : A) : Pair Q :=
  (c.step s.1 a,some (s.2.elim c.start (fun t => c.step t a)))

theorem mark_push (w : List A) (a : A) : c.mark (w++[a]) = c.move (c.mark w) a := by
  classical
  by_cases h : w = []
  · subst w
    simp [mark,move,push,state]
  · simp [mark,move,push,h,List.tail_append_of_ne_nil h]

def startTrace : Trace A Q := (c.mark [],none)
def moveTrace (s : Trace A Q) (a : A) : Trace A Q := (c.move s.1 a,some (s.1,a))

def runTrace (w : List A) := w.foldl c.moveTrace c.startTrace

theorem trace_state (w : List A) : (c.runTrace w).1 = c.mark w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [runTrace,List.foldl_append,mark_push]
    exact congrArg (fun s => c.move s a) ih

def output (s : Trace A Q) : ℚ :=
  s.2.elim 0 fun t => (c.increment t.1.1 t.2 : ℚ) -
    t.1.2.elim 0 (fun q => (c.increment q t.2 : ℚ))

theorem output_eta (f : List A → ℤ) (h : c.Tracks f) (w : List A) :
    c.output (c.runTrace w) = eta (fun v => (f v : ℚ)) w := by
  induction w using List.reverseRecOn with
  | nil => simp [output,runTrace,startTrace,eta,delta]
  | append_singleton w a _ =>
    have e : (c.runTrace (w++[a])).2 = some (c.mark w,a) := by
      rw [runTrace,List.foldl_append]
      exact congrArg (fun s => some (s,a)) (c.trace_state w)
    rw [output,e,eta_expansion,List.dropLast_concat]
    by_cases hw : w = []
    · subst w
      have hs := h.2 [] a
      simp [h.1] at hs
      simp [mark,hs,h.1]
    · simp [mark,hw,List.tail_append_of_ne_nil hw,h.2]
      ring

end Controller

namespace Menu
variable [Fintype A] (d : I → Dictionary A L)

abbrev State := Σ i : I, Controller.Trace A (d i).State

def origin (i : I) : State d := ⟨i,(d i).machine.startTrace⟩
def step (s : State d) (a : A) : State d := ⟨s.1,(d s.1).machine.moveTrace s.2 a⟩
def output (s : State d) : ℚ := (d s.1).machine.output s.2

def profile (w : List A) (i : I) : ℚ := (d i).savings w

theorem simulate (i : I) (w : List A) (s : Controller.Trace A (d i).State) :
    w.foldl (step d) ⟨i,s⟩ = ⟨i,w.foldl (d i).machine.moveTrace s⟩ := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

variable [AddCommGroup E] [Module ℚ E] (P : (I → ℚ) →ₗ[ℚ] E)

/-- The readout projection can request the whole profile, selected
coordinates, or differences from a fixed reference. -/
def series : Series A (State d) E where
  init := output d
  letter a := LinearMap.pi fun s => LinearMap.proj (step d s a)
  project := P.comp (LinearMap.pi fun i => LinearMap.proj (origin d i))

theorem column_eq (w : List A) (s : State d) :
    (series d P).column w s = output d (w.foldl (step d) s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

theorem computes : (series d P).Computes (P ∘ profile d) := by
  intro w
  have h : (fun i => (series d P).column w (origin d i)) = eta (profile d) w := by
    funext i
    rw [column_eq,origin,simulate]
    exact (d i).machine.output_eta _ (d i).tracks _
  change P (fun i => (series d P).column w (origin d i)) = _
  rw [h]
  simp [eta,delta]

variable [Fintype I]

theorem rank (K : ℕ) :
    rho (P ∘ profile d) K = Module.finrank ℚ
      ((((series d P).imageSum)^[min (K+1) (Fintype.card (State d))]
        ((series d P).band 0 (Fintype.card (State d)))).map (series d P).project) :=
  (series d P).rank_algorithm _ (computes d P) K

theorem short (K : ℕ) :
    tailSpace (P ∘ profile d) K = Submodule.span ℚ
      {v | ∃ w, K < w.length ∧ w.length ≤ K+1+Fintype.card (State d) ∧
        eta (P ∘ profile d) w = v} :=
  (series d P).tail_short _ (computes d P) K

end Menu
end
end SSM.Rows
#print axioms SSM.Rows.Controller.output_eta
#print axioms SSM.Rows.Menu.computes
#print axioms SSM.Rows.Menu.rank
#print axioms SSM.Rows.Menu.short
