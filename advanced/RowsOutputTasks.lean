import RowsOutputProgram

/-! One specification for the three requested output tasks. The arbitrary
winner task accepts every maximizer separately at each history. -/
namespace SSM.Rows.Menu
noncomputable section
open scoped Classical
open Separation SSM.Exposed
variable {I A Y : Type} {L : ℕ} [Fintype I] (d : I → Dictionary A L)

inductive Task : Reference d → {Y : Type} → ((I → ℤ) → Y → Prop) → Prop
  | value : Task none System.Value
  | choice (j : maxima d) : Task (some j) Wins
  | winners (j : maxima d) : Task (some j) System.Winners

variable [Fintype A] [Nonempty I] {r : Reference d} {legal : (I → ℤ) → Y → Prop}

abbrev Aux := (system d).Control (representatives d)

def control (w : Stream A) : Aux d := (system d).aux (representatives d) w

omit [Fintype A] in
theorem answer (task : Task d r legal) (f : I → ℤ) : ∃ y, legal f y := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have w : Wins f i := fun j => h _ (Finset.mem_univ j)
  cases task with
  | value => exact ⟨_,i,w,rfl⟩
  | choice => exact ⟨i,w⟩
  | winners => exact ⟨{j | Wins f j},fun _ => Iff.rfl⟩

theorem compatible (task : Task d r legal) {x y : Stream A} (same : control d x = control d y)
    (profile : score (selected d r) (rows x) = score (selected d r) (rows y)) :
    ∀ z, legal (values d x) z → legal (values d y) z := by
  have h : projectZ d r ((system d).total (system d).o x) =
      projectZ d r ((system d).total (system d).o y) := by
    rw [total_eq,total_eq]
    funext i
    apply (Int.cast_injective (α:=ℚ))
    rw [← selected_score,← selected_score,profile]
  rw [← total_eq,← total_eq]
  cases task with
  | value =>
    have prof := (system d).scores_eq (L:=maxima d) (x:=x) (y:=y) h
    rintro _ ⟨i,win,rfl⟩
    have e := (system d).recover_winner (representatives d) same prof i win
    rw [add_zero] at e
    exact ⟨i,(system d).transfer_winner (representatives d) same prof i win,e.symm⟩
  | choice ref =>
    have prof := (system d).gaps_eq (L:=maxima d) (ref:=ref.val) (x:=x) (y:=y) h
    exact (system d).transfer_winner (representatives d) same prof
  | winners ref =>
    have prof := (system d).gaps_eq (L:=maxima d) (ref:=ref.val) (x:=x) (y:=y) h
    have rev := (system d).gaps_eq (L:=maxima d) (ref:=ref.val) (x:=y) (y:=x) h.symm
    intro B ok i
    exact (ok i).trans ⟨(system d).transfer_winner (representatives d) same prof i,
      (system d).transfer_winner (representatives d) same.symm rev i⟩

def noCommon (legal : (I → ℤ) → Y → Prop) (f g : I → ℤ) := ∀ z, legal f z → ¬legal g z

theorem separates (task : Task d r legal) :
    ∃ C : ℕ, ∀ x y : (system d).Loop, projectZ d r x.val ≠ projectZ d r y.val →
      x.Test C (noCommon legal) y := by
  have rep (i : maxima d) : (system d).Represents i.val :=
    (system d).exposed_rep ((representatives d).1 _ i.property)
  obtain ⟨C,dec⟩ := (system d).separate_decisions
  cases task with
  | value =>
    obtain ⟨B,h⟩ := (system d).separate_values
    refine ⟨B,?_⟩
    intro x y ne
    obtain ⟨i,e⟩ := Function.ne_iff.mp ne
    obtain ⟨z,len,split⟩ := h x y i.val (rep i) e
    refine ⟨z,len,?_⟩
    rintro _ ⟨a,ha,eq⟩ ⟨b,hb,eq'⟩
    exact split a b ha hb (eq.trans eq'.symm)
  | choice ref =>
    refine ⟨C,?_⟩
    intro x y ne
    obtain ⟨i,e⟩ := Function.ne_iff.mp ne
    exact dec x y i.val ref.val (rep i) (rep ref) e
  | winners ref =>
    refine ⟨C,?_⟩
    intro x y ne
    obtain ⟨i,e⟩ := Function.ne_iff.mp ne
    obtain ⟨z,len,split⟩ := dec x y i.val ref.val (rep i) (rep ref) e
    refine ⟨z,len,?_⟩
    intro B h g
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (x.outcome z) Finset.univ_nonempty
    have w : Wins (x.outcome z) a := fun j => ha _ (Finset.mem_univ j)
    exact split a w ((g a).mp ((h a).mpr w))

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.separates
#print axioms SSM.Rows.Menu.compatible
