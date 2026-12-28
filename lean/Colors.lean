import Std

/- Finite row-count argument for comparable red sets. Supports of the two
   colors are Boolean functions. The cost of a side counts its cells.
   Reassigning small cells to fresh columns is a separate argument. -/
namespace Colors

variable {R : Type}

def bit (x : Bool) : Nat := if x then 1 else 0

def count (v : R → Bool) : List R → Nat
  | [] => 0
  | x :: xs => bit (v x) + count v xs

structure Event (R : Type) where
  red : R → Bool
  blue : R → Bool
  redCost : Nat
  blueCost : Nat

def Event.tracks (a : Event R) (x : R → Bool) : Prop :=
  (∀ t, a.red t = true → x t = true) ∧ (∀ t, a.blue t = true → x t = false)

def Event.value (a : Event R) (rs : List R) (p : Nat) : Prop :=
  count a.red rs + count a.blue rs = p + a.redCost + a.blueCost

def forward (a b : Event R) (g : R → Bool) (t : R) : Bool :=
  a.red t || b.blue t || g t

def reverse (a b : Event R) (t : R) : Bool :=
  a.blue t || b.red t

theorem local_count {x y a b c d g : Bool}
    (xy : x = true → y = true)
    (hit : x = false → y = true → g = true)
    (ar : a = true → x = true) (ab : b = true → x = false)
    (br : c = true → y = true) (bb : d = true → y = false) :
    bit a + bit b + bit c + bit d ≤ bit (a || d || g) + bit (b || c) := by
  revert x y a b c d g
  decide

variable {x y g : R → Bool} {a b : Event R} {rs : List R} {p : Nat}

theorem total_count (ax : a.tracks x) (by' : b.tracks y)
    (xy : ∀ t, x t = true → y t = true)
    (hit : ∀ t, x t = false → y t = true → g t = true) (rows : List R) :
    count a.red rows + count a.blue rows + count b.red rows + count b.blue rows ≤
      count (forward a b g) rows + count (reverse a b) rows := by
  induction rows with
  | nil => simp [count]
  | cons t ts ih =>
    have h := local_count (xy t) (hit t) (ax.1 t) (ax.2 t) (by'.1 t) (by'.2 t)
    simp only [count,forward,reverse]
    simp only [forward,reverse] at ih
    omega

theorem comparable (ax : a.tracks x) (by' : b.tracks y)
    (xy : ∀ t, x t = true → y t = true)
    (hit : ∀ t, x t = false → y t = true → g t = true)
    (av : a.value rs p) (bv : b.value rs p) :
    p + a.redCost + b.blueCost + 1 ≤ count (forward a b g) rs ∨
    p + a.blueCost + b.redCost ≤ count (reverse a b) rs := by
  have h := total_count ax by' xy hit rs
  unfold Event.value at av bv
  omega

theorem same (ax : a.tracks x) (bx : b.tracks x)
    (av : a.value rs p) (bv : b.value rs p) :
    p + a.redCost + b.blueCost ≤ count (fun t => a.red t || b.blue t) rs ∨
    p + a.blueCost + b.redCost ≤ count (reverse a b) rs := by
  have h := comparable (g:=fun _ => false) ax bx (fun _ h => h)
    (fun _ h k => by simp_all) av bv
  have eq : forward a b (fun _ => false) = (fun t => a.red t || b.blue t) := by
    funext t
    simp [forward]
  rw [eq] at h
  exact h.imp (fun u => Nat.le_of_succ_le u) id

-- Last-visit summation. At a given rank h, v h paths visit an event
-- and l h of those paths visit for the last time. The conditional
-- bound is in integer form, so no independence of ranks is assumed.
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem last_visit (v l : Nat → Nat) (n a b paths : Nat)
    (good : ∀ i, i<n → a*v i ≤ b*l i) (last : total l n ≤ paths) :
    a*total v n ≤ b*paths := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left b last)
  clear last
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,Nat.mul_add]
    exact Nat.add_le_add (ih (fun i hi => good i (by omega))) (good n (by omega))

#print axioms local_count
#print axioms comparable
#print axioms same
#print axioms last_visit
end Colors
