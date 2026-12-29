import TwoScaleSpace
import WindowHistogram

/-! An exact replacement for a bounded reconstruction error in the invisible
directions. The final automaton state suffices to undo the potential. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

open SSM.Window
variable (z : Q → Vec d)

def normalized (x : List A) :=
  val M M.o x - z M.o + z (run M.step M.o x)

theorem delta_stops (j : ℕ) (a : A) (x : List A) :
    delta (normalized M z) (a::x) -
      delta (normalized M z) ((a::x).take (j+1)) ∈ V M z j := by
  by_cases h : x.length ≤ j
  · rw [List.take_of_length_le (by simp; omega : (a::x).length ≤ j+1),sub_self]
    exact Submodule.zero_mem _
  let u := x.take j
  let v := x.drop j
  have block : Past.Block M.step j (run M.step (M.step M.o a) u) (run M.step M.o u) :=
    common_le_block M ⟨u,_,_,by simp [u]; omega,rfl,rfl⟩
  have e := path_mod M z j v _ _ block
  have split (p : Q) : val M p x = val M p u + val M (run M.step p u) v :=
    by simpa only [u,v,List.take_append_drop] using val_append M p u v
  have step (p : Q) : run M.step p x = run M.step (run M.step p u) v :=
    by simpa only [u,v,List.take_append_drop] using run_append M.step p u v
  rw [List.take_succ_cons,delta,delta,List.tail_cons,List.tail_cons]
  change normalized M z (a::x) - normalized M z x -
    (normalized M z (a::u) - normalized M z u) ∈ _
  unfold normalized
  rw [show val M M.o (a::x) = pay M M.o a + val M (M.step M.o a) x from rfl,
      show val M M.o (a::u) = pay M M.o a + val M (M.step M.o a) u from rfl,
      run,run,split,split,step,step]
  convert e using 1
  abel

variable [Fintype A]

theorem residual (j : ℕ) (x : List A) :
    normalized M z x - table (normalized M z) (j+1) (hist (j+1) x) ∈ V M z j := by
  induction x with
  | nil => simp [normalized,val,path,run,table_nil]
  | cons a x ih =>
    have inc := table_cons (normalized M z) (le_refl (j+1)) a x
    have h := delta_stops M z j a x
    rw [← inc,delta,List.tail_cons] at h
    convert Submodule.add_mem _ ih h using 1
    abel

/-- If the histogram and control agree, all remaining differences live in V.
No control is charged to the reader beyond the final state of the automaton. -/
theorem observation_space {j : ℕ} {x y : List A}
    (eq : hist (j+1) x = hist (j+1) y)
    (endpt : run M.step M.o x = run M.step M.o y) :
    val M M.o x - val M M.o y ∈ V M z j := by
  have a := residual M z j x
  rw [eq] at a
  have h := Submodule.sub_mem _ a (residual M z j y)
  rw [sub_sub_sub_cancel_right,normalized,normalized,endpt,add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right] at h
  exact h


end
end SSM.TwoScale

#print axioms SSM.TwoScale.delta_stops
#print axioms SSM.TwoScale.residual
#print axioms SSM.TwoScale.observation_space
