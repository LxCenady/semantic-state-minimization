import Std

/- Discrete interval reconstruction and the obstruction to sums
   of terms, each of which misses a varying coordinate. -/
namespace Interaction

abbrev Score := Nat → Nat → Int

def rectangle (g : Score) (i j : Nat) :=
  g i (j+1) - g i j - g (i+1) (j+1) + g (i+1) j

def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixSum f n + f n

theorem telescope (f : Nat → Int) (n : Nat) :
    prefixSum (fun i => f i - f (i+1)) n = f 0 - f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum,ih]
    omega

theorem one_end (g : Score) (zero : ∀ i, g i i = 0)
    (singleton : ∀ i, g i (i+1) = 0) (n : Nat) :
    prefixSum (fun i => rectangle g i n) n = g 0 (n+1) - g 0 n := by
  have h := telescope (fun i => g i (n+1) - g i n) n
  have eq : (fun i => rectangle g i n) =
      (fun i => g i (n+1) - g i n - (g (i+1) (n+1) - g (i+1) n)) := by
    funext i
    unfold rectangle
    omega
  rw [eq,h,zero,singleton]
  omega

theorem intervals (g : Score) (zero : ∀ i, g i i = 0)
    (singleton : ∀ i, g i (i+1) = 0) (n : Nat) :
    prefixSum (fun j => prefixSum (fun i => rectangle g i j) j) n = g 0 n := by
  induction n with
  | zero => simp [prefixSum,zero]
  | succ n ih =>
    rw [prefixSum,ih,one_end g zero singleton n]
    omega

theorem cut_cancels (g : Score) (i j k : Nat)
    (add : ∀ x y, (x = i ∨ x = i+1) → (y = j ∨ y = j+1) →
      g x y = g x k + g k y) : rectangle g i j = 0 := by
  have a := add i j (.inl rfl) (.inl rfl)
  have b := add (i+1) j (.inr rfl) (.inl rfl)
  have c := add i (j+1) (.inl rfl) (.inr rfl)
  have d := add (i+1) (j+1) (.inr rfl) (.inr rfl)
  unfold rectangle
  omega

-- A cube assignment is given by the list of coordinates turned on.
-- This indexing avoids choosing an order on the underlying coordinates.
abbrev Term := List Nat → Int

def alt (f : Term) : List Nat → List Nat → Int
  | [], nilOrMore => f nilOrMore
  | i::rest, on => alt f rest (i::on) - alt f rest on

def misses (f : Term) (i : Nat) : Prop :=
  ∀ before after, f (before ++ i::after) = f (before ++ after)

theorem ignore (f : Term) {i : Nat} (h : misses f i) (ls before after : List Nat) :
    alt f ls (before ++ i::after) = alt f ls (before ++ after) := by
  induction ls generalizing before with
  | nil => exact h before after
  | cons j ls ih =>
    rw [alt,alt,ih before]
    rw [show j::(before ++ i::after) = (j::before) ++ i::after by rfl,
        ih (j::before)]
    rfl

theorem missing_zero (f : Term) {i : Nat} (h : misses f i) (ls on : List Nat)
    (mem : i ∈ ls) : alt f ls on = 0 := by
  induction ls generalizing on with
  | nil => simp at mem
  | cons j ls ih =>
    rw [alt]
    rcases List.mem_cons.mp mem with eq|mem
    · subst j
      have same : alt f ls (i::on) = alt f ls on := ignore f h ls [] on
      omega
    · rw [ih _ mem,ih _ mem]
      omega

def total (ts : List Term) (on : List Nat) := (ts.map (fun t => t on)).sum

theorem plus (f g : Term) (ls on : List Nat) :
    alt (fun x => f x + g x) ls on = alt f ls on + alt g ls on := by
  induction ls generalizing on with
  | nil => rfl
  | cons j ls ih =>
    simp only [alt,ih]
    omega

theorem nonzero_requires_cover (ls : List Nat) (ts : List Term)
    (nz : alt (total ts) ls [] ≠ 0) :
    ∃ t ∈ ts, ∀ i ∈ ls, ¬misses t i := by
  induction ts with
  | nil =>
    have empty : ∀ on, alt (total []) ls on = 0 := by
      clear nz
      induction ls with
      | nil => simp [alt,total]
      | cons j ls ih => simp [alt,ih]
    exact False.elim (nz (empty []))
  | cons t ts ih =>
    by_cases h : ∃ i ∈ ls, misses t i
    · obtain ⟨i,mem,ht⟩ := h
      have eq : total (t::ts) = fun x => t x + total ts x := by
        funext x
        simp [total]
      rw [eq,plus,missing_zero t ht ls [] mem,Int.zero_add] at nz
      obtain ⟨f,hf,all⟩ := ih nz
      exact ⟨f,List.mem_cons_of_mem _ hf,all⟩
    · exact ⟨t,by simp,fun i hi ht => h ⟨i,hi,ht⟩⟩

#print axioms intervals
#print axioms cut_cancels
#print axioms missing_zero
#print axioms nonzero_requires_cover
end Interaction
