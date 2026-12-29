import Mathlib.Tactic
import CycleDefect

/-! A direct substitute for the Euler-tour step of Proposition 5. A
single fixed loop contains a return gadget for each edge. Replacing one
gadget subtracts one edge reward plus a potential difference. -/
namespace SSM.Exposed
noncomputable section
open scoped Classical
open SSM.CycleDefect

structure System (Q A J : Type) where
  step : Q → A → Q
  o : Q
  weight : Q → A → J → ℤ
  connected : ∀ p q, ∃ w, run step p w = q

namespace System
variable {Q A J : Type} (d : System Q A J)

def total (p : Q) (w : List A) (j : J) := score d.step (fun p a => d.weight p a j) p w

theorem total_append (p : Q) (x y : List A) (j : J) :
    d.total p (x++y) j = d.total p x j + d.total (run d.step p x) y j :=
  score_append _ _ _ _ _

structure Loop where
  word : List A
  closed : run d.step d.o word = d.o

def back (p : Q) := (d.connected p d.o).choose
def access (p : Q) := (d.connected d.o p).choose
def potential (p : Q) := d.total p (d.back p)

variable {d}

namespace Loop

def val (x : d.Loop) := d.total d.o x.word

def join (x y : d.Loop) : d.Loop :=
  ⟨x.word++y.word,by rw [run_append,x.closed,y.closed]⟩

theorem join_val (x y : d.Loop) (i : J) : (x.join y).val i = x.val i + y.val i := by
  simp only [join,val,total_append,x.closed]

theorem join_len (x y : d.Loop) :
    (x.join y).word.length = x.word.length + y.word.length := List.length_append

def times (x : d.Loop) : ℕ → d.Loop
  | 0 => ⟨[],rfl⟩
  | n+1 => x.join (times x n)

theorem times_val (x : d.Loop) (n : ℕ) (i : J) : (x.times n).val i = n*x.val i := by
  induction n with
  | zero => change 0 = _; simp
  | succ n ih => rw [times,join_val,ih]; push_cast; ring

theorem times_len (x : d.Loop) (n : ℕ) : (x.times n).word.length = n*x.word.length := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times,join_len,ih]; ring

/-- A uniform replacement is available for every edge of the graph.
The same return potentials are used for every replacement. -/
def Rich (x : d.Loop) := ∀ p a, ∃ z : d.Loop, ∀ i,
  z.val i = x.val i - d.weight p a i + d.potential p i - d.potential (d.step p a) i

theorem Rich.join {x : d.Loop} (h : x.Rich) (y : d.Loop) : (x.join y).Rich := by
  intro p a
  obtain ⟨z,hz⟩ := h p a
  refine ⟨z.join y,fun i => ?_⟩
  rw [join_val,hz,join_val]
  ring

theorem Rich.times {x : d.Loop} (h : x.Rich) {n : ℕ} (pos : 0 < n) : (x.times n).Rich := by
  cases n with
  | zero => omega
  | succ n => exact h.join _

end Loop

variable (d)

def gadget (e : Q × A) : d.Loop :=
  ⟨d.access e.1 ++ (e.2::d.back (d.step e.1 e.2)),by
    rw [run_append,show run d.step d.o (d.access e.1) = e.1 from (d.connected _ _).choose_spec,run]
    exact (d.connected _ _).choose_spec⟩

def short (p : Q) : d.Loop :=
  ⟨d.access p ++ d.back p,by
    rw [run_append,show run d.step d.o (d.access p) = p from (d.connected _ _).choose_spec]
    exact (d.connected _ _).choose_spec⟩

theorem gadget_diff (p : Q) (a : A) (i : J) :
    (d.short p).val i = (d.gadget (p,a)).val i - d.weight p a i +
      d.potential p i - d.potential (d.step p a) i := by
  simp only [Loop.val,short,gadget,potential,total,score_append,
    show run d.step d.o (d.access p) = p from (d.connected _ _).choose_spec,score]
  ring

def visit : List (Q × A) → d.Loop
  | [] => ⟨[],rfl⟩
  | e::l => (d.gadget e).join (visit l)

theorem replace_one (l : List (Q × A)) (p : Q) (a : A) (h : (p,a) ∈ l) :
    ∃ z : d.Loop, ∀ i, z.val i = (d.visit l).val i - d.weight p a i +
      d.potential p i - d.potential (d.step p a) i := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    rcases List.mem_cons.mp h with rfl|mem
    · refine ⟨(d.short p).join (d.visit l),fun i => ?_⟩
      rw [Loop.join_val,d.gadget_diff,visit,Loop.join_val]
      ring
    · obtain ⟨x,hx⟩ := ih mem
      refine ⟨(d.gadget e).join x,fun i => ?_⟩
      rw [Loop.join_val,hx,visit,Loop.join_val]
      ring

def universal [Fintype Q] [Fintype A] := d.visit Finset.univ.toList

theorem rich [Fintype Q] [Fintype A] : d.universal.Rich :=
  fun p a => d.replace_one _ p a (by simp)

variable {d}
namespace Loop

/-- The cost of a replacement depends only on the fixed center and graph. -/
theorem Rich.subtract [Fintype Q] [Fintype A] {x : d.Loop} (h : x.Rich) :
    ∃ C : ℕ, ∀ p w, ∃ z : d.Loop, z.word.length ≤ w.length*C ∧
    ∀ i, z.val i = w.length*x.val i - d.total p w i +
      d.potential p i - d.potential (run d.step p w) i := by
  choose f hf using h
  let C := Finset.univ.sup (fun e : Q × A => (f e.1 e.2).word.length)
  refine ⟨C,?_⟩
  intro p w
  induction w generalizing p with
  | nil =>
    refine ⟨⟨[],rfl⟩,by simp,fun i => ?_⟩
    simp [val,total,score,run]
  | cons a w ih =>
    obtain ⟨z,hz,e⟩ := ih (d.step p a)
    have le : (f p a).word.length ≤ C :=
      Finset.le_sup (f:=fun e : Q × A => (f e.1 e.2).word.length) (Finset.mem_univ (p,a))
    refine ⟨(f p a).join z,?_,fun i => ?_⟩
    · rw [join_len,List.length_cons,Nat.succ_mul]
      omega
    · rw [join_val,hf,e,List.length_cons,run]
      have wt : d.total p (a::w) i = d.weight p a i + d.total (d.step p a) w i := rfl
      rw [wt]
      push_cast
      ring

theorem Rich.suffix [Fintype Q] [Fintype A] {w : d.Loop} (h : w.Rich) :
    ∃ C : ℕ, ∀ (x y : d.Loop) (T : ℕ), x.word.length+y.word.length ≤ T →
    ∃ z : d.Loop, z.word.length ≤ T*C ∧
      ∀ i, z.val i = T*w.val i - x.val i - y.val i := by
  obtain ⟨B,b⟩ := h.subtract
  let C := max B w.word.length
  refine ⟨C,?_⟩
  intro x y T enough
  obtain ⟨a,la,ha⟩ := b d.o x.word
  obtain ⟨c,lc,hc⟩ := b d.o y.word
  let n := T-(x.word.length+y.word.length)
  have len : T = x.word.length+y.word.length+n := by unfold n; omega
  refine ⟨(a.join c).join (w.times n),?_,fun i => ?_⟩
  · rw [join_len,join_len,times_len,len,add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (la.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (lc.trans (Nat.mul_le_mul_left _ (le_max_left _ _))))
      (Nat.mul_le_mul_left _ (le_max_right _ _))
  · rw [join_val,join_val,times_val,ha,hc,x.closed,y.closed,len]
    change _ = _ - d.total d.o x.word i - d.total d.o y.word i
    push_cast
    ring

end Loop
end System
end
end SSM.Exposed
#print axioms SSM.Exposed.System.rich
#print axioms SSM.Exposed.System.Loop.Rich.suffix
