import OrderedConditionalMass

/-! A path is a reduced candidate in one old run, together with the
remaining joint suffix at its canonical endpoint. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (a : A) (s : Pattern A B) (ban : Finset B) (k : ℕ)
variable (u : List B) (t : Pattern A B) (c : A) (b : B)

def Path : Prop :=
  u.length = k ∧ u.Chain' (· ≠ ·) ∧ (∀ d ∈ ban, u.head? ≠ some d) ∧
    follow s (u.map (Prod.mk a)) = some t

theorem path_zero : Path a s ban 0 u t ↔ u = [] ∧ s = t := by
  cases u <;> simp [Path,follow]

theorem path_none : ¬Path a [] ban (k+1) u t := by
  cases u <;> simp [Path,follow,Runs.next]

theorem path_skip (h : ¬(c = a ∧ b ∉ ban)) :
    Path a ((c,b)::s) ban (k+1) u t ↔ Path a s ban (k+1) u t := by
  cases u with
  | nil => simp [Path]
  | cons d u =>
    simp only [Path]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hb => ?_
    have e : (a,d) ≠ (c,b) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact h ⟨rfl,fun hd => hb _ hd rfl⟩
    simp only [map_cons,follow,Runs.next,if_neg e]

theorem path_first (hb : b ∉ ban) :
    Path a ((a,b)::s) ban (k+1) (b::u) t ↔ Path a s {b} k u t := by
  have hx : ∀ d ∈ ban, (b::u).head? ≠ some d := by
    intro d hd e
    exact hb ((Option.some.inj e : b = d).symm ▸ hd)
  have hh : (b::u).Chain' (· ≠ ·) ↔ u.Chain' (· ≠ ·) ∧ u.head? ≠ some b := by
    cases u <;> simp [List.chain'_cons,ne_comm,and_comm]
  rw [Path,Path,hh]
  simp only [length_cons,Nat.succ.injEq]
  apply and_congr_right
  intro _
  rw [and_iff_right hx, and_assoc]
  simp [follow,Runs.next]

theorem path_later (h : u.head? ≠ some b) :
    Path a ((a,b)::s) ban (k+1) u t ↔ Path a s (insert b ban) (k+1) u t := by
  cases u with
  | nil => simp [Path]
  | cons d u =>
    have e : (a,d) ≠ (a,b) := fun he => h (congrArg some (Prod.mk.inj he).2)
    simp only [Path,map_cons,follow,Runs.next,if_neg e,Finset.forall_mem_insert]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      (and_iff_right h).symm

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.path_skip
#print axioms SSM.OrderedWorkload.Conditional.path_first
#print axioms SSM.OrderedWorkload.Conditional.path_later
