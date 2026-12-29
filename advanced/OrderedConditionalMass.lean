import OrderedConditional

/-! Backward recurrence with suffix-dependent terminal weights.
The forbidden set records the previous letter and candidates already
examined at the current depth. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (a : A) (W : Pattern A B → ℕ)

def mass : Pattern A B → Finset B → ℕ → ℕ
  | s, _, 0 => W s
  | [], _, _+1 => 0
  | (c,b)::s, ban, k+1 =>
    if c = a ∧ b ∉ ban then mass s {b} k + mass s (insert b ban) (k+1)
    else mass s ban (k+1)

def after (b : B) (s : Pattern A B) (k : ℕ) := mass a W s {b} k

def hidden (b : B) (s : Pattern A B) (k : ℕ) :=
  match Runs.next (a,b) s with
  | none => 0
  | some t => after a W b t k

theorem mass_split (b : B) (s : Pattern A B) (ban : Finset B) (k : ℕ) (hb : b ∉ ban) :
    mass a W s ban (k+1) = mass a W s (insert b ban) (k+1) + hidden a W b s k := by
  induction s generalizing ban with
  | nil => simp [mass,hidden,Runs.next]
  | cons p s ih =>
    obtain ⟨c,d⟩ := p
    by_cases h : c = a
    · subst c
      by_cases e : d = b
      · subst d
        simp [mass,hb,hidden,Runs.next,after,Nat.add_comm]
      · have hh : hidden a W b ((a,d)::s) k = hidden a W b s k :=
          by simp [hidden,Runs.next,Ne.symm e]
        rw [hh,mass]; conv_rhs => lhs; rw [mass]
        by_cases hd : d ∈ ban
        · simpa [hd] using ih ban hb
        · simp only [hd,Finset.mem_insert,e,or_self,not_false_eq_true,and_self,if_true]
          rw [ih (insert d ban) (by simp [hb,Ne.symm e]),Finset.insert_comm b d,Nat.add_assoc]
    · have hh : hidden a W b ((c,d)::s) k = hidden a W b s k :=
        by simp [hidden,Runs.next,Ne.symm h]
      rw [hh,mass]; conv_rhs => lhs; rw [mass]
      simpa [h] using ih ban hb

theorem after_zero (b : B) (s : Pattern A B) : after a W b s 0 = W s := by
  rw [after,mass]

theorem after_sub (b : B) (s : Pattern A B) (k : ℕ) :
    after a W b s (k+1) = mass a W s ∅ (k+1) - hidden a W b s k := by
  rw [mass_split a W b s ∅ k (by simp),Nat.add_sub_cancel]
  rfl

theorem total_step (b : B) (s : Pattern A B) (k : ℕ) :
    mass a W ((a,b)::s) ∅ (k+1) = after a W b s (k+1) + after a W b s k := by
  simp [mass,after,Nat.add_comm]

/-- The number of available cells for this old signature. -/
def cells (a : A) (s : Pattern A B) := (s.filter (fun p => p.1 = a)).length

theorem mass_zero (s : Pattern A B) (ban : Finset B) (k : ℕ) (h : cells a s < k) :
    mass a W s ban k = 0 := by
  induction s generalizing k ban with
  | nil => cases k with
    | zero => omega
    | succ _ => rw [mass]
  | cons p s ih =>
    obtain ⟨c,b⟩ := p
    cases k with
    | zero => omega
    | succ k =>
      rw [mass]
      by_cases e : c = a
      · subst c
        have hs : cells a s < k := by simpa [cells] using h
        rw [ih _ _ hs,ih _ (k+1) (by omega),ih ban (k+1) (by omega)]
        simp
      · have hs : cells a s < k+1 := by simpa [cells,e] using h
        rw [if_neg (by simp [e]),ih _ _ hs]

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.after_sub
#print axioms SSM.OrderedWorkload.Conditional.total_step
#print axioms SSM.OrderedWorkload.Conditional.mass_zero
