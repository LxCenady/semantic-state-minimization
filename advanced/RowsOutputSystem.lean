import RowsScale
import ExposedTransfer

/-! Restrict the joint controller to states reached from the empty row.
A separator resets it, so the restricted graph is strongly connected.
This permits the score-separation lemmas of Proposition 5 to be applied
without giving the machine counts crossing a separator. -/
namespace SSM.Rows.Menu
noncomputable section
open scoped Classical
open SSM.Exposed SSM.CycleDefect
variable {I A : Type} {L : ℕ} [Fintype A] (d : I → Dictionary A L)

abbrev Joint := Set.range (controller d).ctrl

def position (x : Stream A) : Joint d := ⟨_,x,rfl⟩

def transition (s : Joint d) (a : Option A) : Joint d :=
  ⟨(controller d).move s.val a,by
    obtain ⟨w,e⟩ := s.property
    exact ⟨w++[a],by rw [Program.ctrl_push,e]⟩⟩

theorem advance (w : Stream A) (a : Option A) :
    transition d (position d w) a = position d (w++[a]) :=
  Subtype.ext ((controller d).ctrl_push w a).symm

theorem reset (s : Joint d) : transition d s none = position d [] := by
  apply Subtype.ext
  funext i
  rfl

theorem run_position (w : Stream A) : run (transition d) (position d []) w = position d w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [run_append,ih,run,run,advance]

def system : System (Joint d) (Option A) I where
  step := transition d
  o := position d []
  weight s a i := (controller d).delta s.val i a
  connected p q := by
    obtain ⟨w,hw⟩ := q.property
    exact ⟨none::w,by rw [run,reset,run_position]; exact Subtype.ext hw⟩

def values (w : Stream A) (i : I) := score (d i).savings (rows w)

theorem total_eq (w : Stream A) : (system d).total (system d).o w = values d w := by
  funext i
  change (system d).total (system d).o w i = (controller d).total w i
  induction w using List.reverseRecOn with
  | nil =>
    change 0 = score (d i).savings [[]]
    simp [score,(d i).zero]
  | append_singleton w a ih =>
    rw [System.total_append,ih,Program.total_push]
    have eq : run (system d).step (system d).o w = position d w := run_position d w
    rw [eq]
    simp only [System.total,SSM.CycleDefect.score,add_zero]
    rfl

def batchLoop (xs : Batch A) : (system d).Loop :=
  ⟨serialize xs,by
    change run (transition d) (position d []) _ = position d []
    rw [run_position]
    apply Subtype.ext
    funext i
    change ((controller d).c i).state (scan (serialize xs)).2 =
      ((controller d).c i).state (scan []).2
    simp [scan,scan_serialize]⟩

theorem batch_value (xs : Batch A) (i : I) :
    (batchLoop d xs).val i = score (d i).savings xs := by
  rw [System.Loop.val,total_eq]
  exact score_serialize _ (d i).zero _

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.total_eq
#print axioms SSM.Rows.Menu.batch_value
