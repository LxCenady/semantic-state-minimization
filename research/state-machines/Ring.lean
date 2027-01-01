import FDSM

/-! A nine-position dial. The only operation advances by one. Positions
are zero based. At most one bit can arrive on each tick. -/
namespace Dial
open FDSM
abbrev Pos := Fin 9
abbrev Symbol := Fin 3
def obs : Pos → Symbol := ![0,0,1,0,1,0,2,1,1]
def tick (x : Pos) (_ : Unit) : Pos := x + 1
def ask (x : Pos) (a : Unit) := obs (tick x a)
abbrev cap {S : Type} : S → Unit → ℕ := fun _ _ => 1

/-- Read now from state, then, after a single tick, report the new symbol. -/
def Once {S : Type} (z : Pos → S) (read : S → Symbol) :=
  (∀ x, read (z x) = obs x) ∧ Wires z ask cap

/-- Read now and restore the designated canonical state at every tick. -/
def Forever {S : Type} (z : Pos → S) (read : S → Symbol) :=
  (∀ x, read (z x) = obs x) ∧ Online tick z cap

def save4 : Pos → Fin 4 := ![0,0,1,0,1,2,3,1,1]
def read4 : Fin 4 → Symbol := ![0,1,0,2]
def tag4 (x : Pos) (_ : Unit) : ℕ := ![0,1,0,1,0,0,0,1,0] x
def reply4 (s : Fin 4) (_ : Unit) (i : ℕ) : Symbol :=
  if i = 0 then ![0,0,2,1] s else ![1,1,2,1] s

theorem four : Once save4 read4 := by
  refine ⟨?_,tag4,reply4,?_⟩
  · intro x; fin_cases x <;> rfl
  · intro x a; cases a; fin_cases x <;> decide

def save5 : Pos → Fin 5 := ![0,0,1,0,1,2,3,4,1]
def read5 : Fin 5 → Symbol := ![0,1,0,2,1]
def tag5 (x : Pos) (_ : Unit) : ℕ := ![0,1,0,1,1,0,0,0,0] x
def reply5 (s : Fin 5) (_ : Unit) (i : ℕ) : Fin 5 :=
  if i = 0 then ![0,0,3,4,1] s else ![1,2,3,4,1] s

theorem five : Forever save5 read5 := by
  refine ⟨?_,(online_step _ _ _).mpr ⟨tag5,reply5,?_⟩⟩
  · intro x; fin_cases x <;> rfl
  · intro x a; cases a; fin_cases x <;> decide

variable {S T : Type} {z : Pos → S} {read : S → Symbol}

lemma collision {f : Pos → Unit → T} (hw : Wires z f cap)
    {x y u : Pos} (xy : z x = z y) (xu : z x = z u) :
    f x () = f y () ∨ f x () = f u () ∨ f y () = f u () := by
  obtain ⟨e,d,h⟩ := hw
  have small (v : Pos) : e v () < 2 := (h v ()).1
  have choice : e x () = e y () ∨ e x () = e u () ∨ e y () = e u () := by
    have := small x
    have := small y
    have := small u
    omega
  rw [← (h x ()).2,← (h y ()).2,← (h u ()).2,← xy,← xu]
  rcases choice with h'|h'|h' <;> simp [h']

lemma forget (h : Forever z read) : Once z read := by
  obtain ⟨e,d,h'⟩ := (online_step _ _ _).mp h.2
  exact ⟨h.1,e,(fun s a i => read (d s a i)),fun x a =>
    ⟨(h' x a).1,(congrArg read (h' x a).2).trans (h.1 _)⟩⟩

lemma distinct (h : ∀ x, read (z x) = obs x) {x y} (hne : obs x ≠ obs y) :
    z x ≠ z y := fun he => hne ((h x).symm.trans ((congrArg read he).trans (h y)))

lemma splitA (h : Once z read) : z 0 ≠ z 3 ∨ z 0 ≠ z 5 := by
  by_contra! bad
  have e := collision h.2 bad.1 bad.2
  exact (by decide : ¬(ask 0 () = ask 3 () ∨ ask 0 () = ask 5 () ∨ ask 3 () = ask 5 ())) e

lemma splitB (h : Forever z read) : z 7 ≠ z 8 ∨ z 7 ≠ z 2 ∨ z 7 ≠ z 4 := by
  by_contra! bad
  have w := (online_step _ _ _).mp h.2
  have e : z 8 = z 0 ∨ z 8 = z 3 ∨ z 0 = z 3 := collision w bad.1 bad.2.1
  have d : z 8 = z 0 ∨ z 8 = z 5 ∨ z 0 = z 5 := collision w bad.1 bad.2.2
  have n : z 8 ≠ z 0 := distinct h.1 (by decide)
  have e' : z 0 = z 3 := (e.resolve_left n).resolve_left (distinct h.1 (by decide))
  have d' : z 0 = z 5 := (d.resolve_left n).resolve_left (distinct h.1 (by decide))
  exact (splitA (forget h)).elim (· e') (· d')

lemma pickA (h : Once z read) : ∃ x, obs x = 0 ∧ z 0 ≠ z x := by
  rcases splitA h with e | e
  · exact ⟨3,rfl,e⟩
  · exact ⟨5,rfl,e⟩

lemma pickB (h : Forever z read) : ∃ x, obs x = 1 ∧ z 7 ≠ z x := by
  rcases splitB h with e | e | e
  · exact ⟨8,rfl,e⟩
  · exact ⟨2,rfl,e⟩
  · exact ⟨4,rfl,e⟩

theorem once_min [Fintype S] (h : Once z read) : 4 ≤ Fintype.card S := by
  classical
  obtain ⟨x,hx,ne⟩ := pickA h
  have e0 : obs 0 = 0 := rfl
  have e7 : obs 7 = 1 := rfl
  have e6 : obs 6 = 2 := rfl
  let t : Finset S := {z 0,z x,z 7,z 6}
  have size : t.card = 4 := by
    have d := @distinct S z read h.1
    dsimp only [t]
    rw [Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,
        Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' first | apply And.intro | exact ne | (apply d; simp [hx,e0,e7,e6])
  exact size ▸ Finset.card_le_univ t

theorem forever_min [Fintype S] (h : Forever z read) : 5 ≤ Fintype.card S := by
  classical
  obtain ⟨x,hx,nx⟩ := pickA (forget h)
  obtain ⟨y,hy,ny⟩ := pickB h
  have e0 : obs 0 = 0 := rfl
  have e7 : obs 7 = 1 := rfl
  have e6 : obs 6 = 2 := rfl
  let t : Finset S := {z 0,z x,z 7,z y,z 6}
  have size : t.card = 5 := by
    have d := @distinct S z read h.1
    dsimp only [t]
    rw [Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,
        Finset.card_insert_of_not_mem,Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' first | apply And.intro | exact nx | exact ny | (apply d; simp [hx,hy,e0,e7,e6])
  exact size ▸ Finset.card_le_univ t

#print axioms four
#print axioms five
#print axioms once_min
#print axioms forever_min
end Dial
