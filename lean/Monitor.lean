import Std

/- Cost of independent literal positions and memory to predict permanent merging.
   All symbols below are abstract. The parse-to-copy charging argument is
   separately given in monitor.md. -/
namespace Monitor

def charged : List Nat → Nat
  | [] => 0
  | l :: ls => (if 1 < l then l else 0) + charged ls

theorem charge_positive (ls : List Nat) :
    ls.sum ≤ ls.length ∨ ls.sum + 1 ≤ ls.length + charged ls := by
  induction ls with
  | nil => exact Or.inl (by simp)
  | cons l ls ih =>
    simp only [List.sum_cons, List.length_cons, charged]
    split <;> omega

def threshold (g k : Nat) := max 1 (min g (g + 1 - k))

theorem references_lower_bound {g k : Nat} (hg : 2 ≤ g) (ls : List Nat)
    (covers : ls.sum = g) (budget : charged ls ≤ k) :
    threshold g k ≤ ls.length := by
  have t := charge_positive ls
  have hp : 1 ≤ ls.length := by
    cases ls with
    | nil => simp at covers; omega
    | cons _ _ => simp
  unfold threshold
  omega

theorem reference_lengths_attain {g k : Nat} (hg : 2 ≤ g) :
    ∃ ls : List Nat, ls.sum = g ∧ charged ls ≤ k ∧ ls.length = threshold g k ∧
      ∀ x ∈ ls, 0 < x := by
  have ones (d : Nat) : charged (List.replicate d 1) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, charged, ih]
  let l := min g (max 1 k)
  refine ⟨l :: List.replicate (g-l) 1, ?_, ?_, ?_, ?_⟩
  · simp [l]
    omega
  · simp only [charged, ones]
    unfold l
    split <;> omega
  · simp only [List.length_cons,List.length_replicate,threshold]
    unfold l
    omega
  · intro x hx
    simp at hx
    unfold l at *
    omega

-- A machine with m hidden bits may stop at either absorbing decision.
inductive Phase (m : Nat) where
  | pending (bits : Fin m → Bool)
  | good
  | bad

inductive Action (m : Nat) where
  | ask (i : Fin m)
  | approve
  | deny

variable {m : Nat}
open Phase Action

def step : Phase m → Action m → Phase m
  | good, _ => good
  | bad, _ => bad
  | pending bits, ask i => if bits i then good else bad
  | pending _, approve => good
  | pending _, deny => bad

def cheap : Phase m → Bool
  | good => true
  | _ => false

theorem separated (x y : Phase m) (now : cheap x = cheap y)
    (next : ∀ a, cheap (step x a) = cheap (step y a)) : x = y := by
  cases x <;> cases y <;> try rfl
  all_goals try contradiction
  case pending.bad => exact absurd (next approve) (by simp [step,cheap])
  case bad.pending => exact absurd (next approve) (by simp [step,cheap])
  case pending.pending b c =>
    congr 1
    funext i
    have h := next (ask i)
    cases hb : b i <;> cases hc : c i <;> simp_all [step,cheap]

-- For each reachable phase choose any concrete memory representative.
-- The implementation may have many representatives of the same phase.
def Valid (lo hi : Nat) (s : Phase m) (refs : Nat) : Prop :=
  if cheap s then refs ≤ lo else hi ≤ refs

theorem decode {lo hi : Nat} (sep : lo < hi) {x y : Phase m}
    {r : Nat} (hx : Valid lo hi x r) (hy : Valid lo hi y r) :
    cheap x = cheap y := by
  unfold Valid at hx hy
  cases a : cheap x <;> cases b : cheap y <;> simp_all <;> omega

theorem memory_injection {Q : Type} {g k a : Nat} (gap : a < threshold g k)
    (enc : Phase m → Q) (advance : Q → Action m → Q) (cost : Q → Nat)
    (now : ∀ x, Valid a (threshold g k) x (cost (enc x)))
    (next : ∀ x op, Valid a (threshold g k) (step x op) (cost (advance (enc x) op))) :
    ∀ x y, enc x = enc y → x = y := by
  intro x y h
  apply separated
  · have hx := now x
    rw [h] at hx
    exact decode gap hx (now y)
  · intro op
    have hx := next x op
    rw [h] at hx
    exact decode gap hx (next y op)

theorem constant_when_relaxed {g k a : Nat} (relax : threshold g k ≤ a)
    (x : Phase m) : Valid a (threshold g k) x (threshold g k) := by
  unfold Valid
  split <;> omega

#print axioms charge_positive
#print axioms references_lower_bound
#print axioms reference_lengths_attain
#print axioms separated
#print axioms decode
#print axioms memory_injection
#print axioms constant_when_relaxed

end Monitor
