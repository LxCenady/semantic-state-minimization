import ExposedOverflow
import ExposedMachine

/-! Online finite control for nonclosed prefixes. Equal read profiles
up to a common translation recover every winner's score up to that same
translation, in either direction. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset Separation SSM.CycleDefect
variable {Q A J S : Type} [Fintype Q] [Fintype A] [Fintype J] [Nonempty J]
  (d : System Q A J) {L : Finset J} (reps : d.Reps L)

abbrev Control := Q × (∀ i, (d.mixtures L i reps).Counter)

def aux (w : List A) : d.Control reps :=
  (run d.step d.o w,fun i => (d.mixtures L i reps).save w)

def advance (s : d.Control reps) (a : A) : d.Control reps :=
  (d.step s.1 a,fun i =>
    let m := d.mixtures L i reps
    m.keep ((s.2 i).val + m.charge s.1 a))

theorem advance_correct (w : List A) (a : A) :
    d.aux reps (w++[a]) = d.advance reps (d.aux reps w) a := by
  apply Prod.ext
  · simp [aux,advance,run_append,run]
  · exact funext fun i => (d.mixtures L i reps).save_step w a

def augment (c : Machine A S) : Machine A (S × d.Control reps) where
  initial := (c.initial,d.aux reps [])
  next z n h a := (c.next z.1 n h a,d.advance reps z.2 a)

theorem augment_correct (c : Machine A S) (K : ℕ) (w : List A) :
    (d.augment reps c).state K w = (c.state K w,d.aux reps w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [Machine.update,Machine.update,ih,d.advance_correct]
    rfl

theorem preserve_blind (c : Machine A S)
    (blind : ∀ s n m h g a, c.next s n h a = c.next s m g a) :
    ∀ s n m h g a, (d.augment reps c).next s n h a = (d.augment reps c).next s m g a := by
  intro s n m h g a
  simp only [augment,blind s.1 n m h g a]

theorem recover_winner {x y : List A} {b : ℤ} (same : d.aux reps x = d.aux reps y)
    (prof : ∀ j ∈ L, d.total d.o x j = d.total d.o y j + b)
    (i : J) (win : Wins (d.total d.o x) i) :
    d.total d.o x i = d.total d.o y i + b := by
  let m := d.mixtures L i reps
  exact m.recover (congrFun (congrArg Prod.snd same) i) (congrArg Prod.fst same)
    prof (m.winner_safe x win)

omit [Fintype Q] [Fintype A] in
theorem maximum (w : List A) : ∃ i, Wins (d.total d.o w) i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (d.total d.o w) univ_nonempty
  exact ⟨i,fun j => hi j (mem_univ _)⟩

theorem transfer_winner {x y : List A} {b : ℤ} (same : d.aux reps x = d.aux reps y)
    (prof : ∀ j ∈ L, d.total d.o x j = d.total d.o y j + b)
    (i : J) (win : Wins (d.total d.o x) i) :
    Wins (d.total d.o y) i := by
  obtain ⟨j,hj⟩ := d.maximum y
  have rev : ∀ k ∈ L, d.total d.o y k = d.total d.o x k + -b := by
    intro k hk
    rw [prof k hk]
    ring
  have l := d.recover_winner reps same prof i win
  have h := d.recover_winner reps same.symm rev j hj
  have le := win j
  exact fun k => (hj k).trans (by omega)

def scores (L : Finset J) (v : J → ℤ) (i : L) := v i.val

def gaps (L : Finset J) (ref : J) (v : J → ℤ) (i : L) := v i.val-v ref

omit [Fintype Q] [Fintype A] [Fintype J] [Nonempty J] in
theorem scores_eq {x y : List A}
    (same : scores L (d.total d.o x) = scores L (d.total d.o y)) :
    ∀ j ∈ L, d.total d.o x j = d.total d.o y j + 0 := by
  intro j hj
  rw [add_zero]
  exact congrFun same ⟨j,hj⟩

omit [Fintype Q] [Fintype A] [Fintype J] [Nonempty J] in
theorem gaps_eq {x y : List A} {ref : J}
    (same : gaps L ref (d.total d.o x) = gaps L ref (d.total d.o y)) :
    ∀ j ∈ L, d.total d.o x j = d.total d.o y j + (d.total d.o x ref-d.total d.o y ref) := by
  intro j hj
  have h : d.total d.o x j - d.total d.o x ref = d.total d.o y j - d.total d.o y ref :=
    congrFun same ⟨j,hj⟩
  omega

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.transfer_winner
#print axioms SSM.Exposed.System.preserve_blind
