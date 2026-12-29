import RowsIncrement

/-! A finite transducer for optimal segmentation. It consumes one letter
per transition and does not read the free table. -/
namespace SSM.Rows
open SSM.Exposed SSM.Window
noncomputable section
open scoped Classical
variable {A Q : Type} {L : ℕ}

structure Controller (A Q : Type) where
  start : Q
  step : Q → A → Q
  increment : Q → A → ℤ

namespace Controller
variable (c : Controller A Q)
def state (x : List A) := x.foldl c.step c.start

theorem push (x : List A) (a : A) : c.state (x++[a]) = c.step (c.state x) a := by
  rw [state,List.foldl_append]
  rfl

def Tracks (f : List A → ℤ) : Prop :=
  f [] = 0 ∧ ∀ v a, f (v++[a]) = f v + c.increment (c.state v) a

end Controller

namespace Dictionary
variable [Fintype A] (d : Dictionary A L)

def suffixes (A : Type) [Fintype A] (L : ℕ) :=
  (Finset.range (L+1)).biUnion (words A)

theorem past_short (v : List A) : past L v ∈ suffixes A L := by
  refine Finset.mem_biUnion.mpr ⟨(past L v).length,?_,(mem_words _ _).mpr rfl⟩
  rw [Finset.mem_range,past,List.length_drop]
  omega

abbrev Memory (A : Type) [Fintype A] (L : ℕ) :=
  ↥(suffixes A L) × (Fin (L+1) → Fin (2*L+1))

def summary (v : List A) : Memory A L :=
  (⟨past L v,past_short v⟩,fun i => ⟨d.gap v i.val,by
    have h := d.gap_bound v i.val
    omega⟩)

theorem summary_eq {x y : List A} : d.summary x = d.summary y ↔
    past L x = past L y ∧ ∀ i, i ≤ L → d.gap x i = d.gap y i := by
  constructor
  · intro h
    refine ⟨congrArg (fun s => s.1.val) h,?_⟩
    intro i hi
    exact congrArg (fun s => (s.2 ⟨i,Nat.lt_succ_of_le hi⟩).val) h
  · rintro ⟨hp,hg⟩
    exact Prod.ext (Subtype.ext hp) (funext fun i => Fin.ext (hg i.val (by omega)))

theorem summary_push {x y : List A} (h : d.summary x = d.summary y) (a : A) :
    d.summary (x++[a]) = d.summary (y++[a]) ∧ d.inc x a = d.inc y a := by
  obtain ⟨hp,hg⟩ := d.summary_eq.mp h
  have hi := d.inc_eq hp hg a
  refine ⟨d.summary_eq.mpr ⟨?_,?_⟩,hi⟩
  · cases L with
    | zero => simp [past]
    | succ L => rw [past_snoc,past_snoc,past_mono hp (Nat.le_succ _)]
  · intro i le
    cases i with
    | zero => simp only [gap,before,Nat.sub_zero,List.take_length,Nat.sub_self]
    | succ i => rw [gap_push,gap_push,hg i (by omega),hi]

abbrev State := Set.range d.summary

instance : Fintype d.State := Fintype.ofFinite _

def ofWord (w : List A) : d.State := ⟨d.summary w,w,rfl⟩

def representative (s : d.State) : List A := s.property.choose

theorem representative_ok (x : List A) :
    d.summary (d.representative (d.ofWord x)) = d.summary x :=
  (d.ofWord x).property.choose_spec

def machine : Controller A d.State where
  start := d.ofWord []
  step s a := d.ofWord (d.representative s ++ [a])
  increment s a := d.inc (d.representative s) a

theorem machine_state (x : List A) : d.machine.state x = d.ofWord x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    rw [Controller.push,ih]
    exact Subtype.ext (d.summary_push (d.representative_ok x) a).1

theorem tracks : d.machine.Tracks d.savings := by
  refine ⟨d.zero,?_⟩
  intro x a
  rw [machine_state]
  change (d.best (x++[a]) : ℤ) = d.best x + (d.inc (d.representative (d.ofWord x)) a : ℤ)
  rw [(d.summary_push (d.representative_ok x) a).2,← Int.natCast_add,inc_add]

end Dictionary
end
end SSM.Rows
#print axioms SSM.Rows.Dictionary.summary_push
#print axioms SSM.Rows.Dictionary.machine_state
#print axioms SSM.Rows.Dictionary.tracks
