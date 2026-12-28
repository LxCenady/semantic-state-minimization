import Std

/- Weighted count for the traces of unused cells in the diagonal covering
   argument. Rational weights are represented by naturals with a common
   denominator. No external combinatorics library is needed. -/
namespace Traces

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => binom n k + binom n (k+1)

theorem empty (n k : Nat) (lt : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom,ih k (by omega),ih (k+1) (by omega)]

theorem adjacent (n k : Nat) :
    (k+1)*binom n (k+1) + k*binom n k = n*binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [binom,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at h ⊢
      have : binom n 0 = 1 := by cases n <;> rfl
      rw [this] at h ⊢
      omega
    | succ k =>
      have h := ih (k+1)
      have g := ih k
      simp only [binom,Nat.mul_add,Nat.succ_mul] at h g ⊢
      omega

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

theorem succ (f : Nat → Nat) (n : Nat) : total f (n+1) = total f n + f n := rfl

theorem split (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total]
    omega

theorem plus (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n = total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem scale (f : Nat → Nat) (a n : Nat) :
    total (fun i => f i*a) n = total f n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.add_mul]

theorem mono {f g : Nat → Nat} (n : Nat) (ok : ∀ i, i<n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i h => ok i (by omega))) (ok n (by omega))

theorem sum_binom (n : Nat) : total (binom n) (n+1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have shift := split (binom n) (n+1)
    rw [total,empty n (n+1) (by omega),ih] at shift
    rw [split]
    have eq : (fun i => binom (n+1) (i+1)) = fun i => binom n i + binom n (i+1) :=
      by funext i; rfl
    rw [eq,plus,ih,Nat.pow_succ]
    have h : binom n 0 = 1 := by cases n <;> rfl
    rw [binom]
    omega

def term (w : Nat → Nat) (h t j : Nat) :=
  if t+j ≤ h then binom h j * w (t+j) else 0

def step (h : Nat) (w : Nat → Nat) (t : Nat) :=
  total (term w h t) (h+1)

structure Weights (p L : Nat) (w : Nat → Nat) : Prop where
  zero : w 0 = 3*L
  positive : ∀ t, 0<t → t≤p → t*w t = L

variable {p L : Nat} {w : Nat → Nat}

theorem one (ok : Weights p L w) (n t j : Nat) (hp : n+1 ≤ p) (ht : 0<t) :
    term w (n+1) t j ≤ binom n j * w t := by
  unfold term
  split
  next h =>
    have eq : t*w t = (t+j)*w (t+j) := by
      rw [ok.positive _ ht (by omega),ok.positive (t+j) (by omega) (by omega)]
    have comb : binom (n+1) j * t ≤ binom n j * (t+j) := by
      cases j with
      | zero =>
        have e : binom n 0 = 1 := by cases n <;> rfl
        simp [e,binom]
      | succ k =>
        have h' := adjacent n k
        have g := Nat.mul_le_mul_right (binom n k) (show t+k ≤ n by omega)
        rw [binom,Nat.add_mul,Nat.mul_add]
        rw [Nat.add_mul] at g
        have r : binom n k*t ≤ binom n (k+1)*(k+1) := by
          rw [Nat.mul_comm (binom n k),Nat.mul_comm (binom n (k+1))]
          omega
        omega
    apply Nat.le_of_mul_le_mul_right _ ht
    calc
      _ = binom (n+1) j * t * w (t+j) := by ac_rfl
      _ ≤ binom n j * (t+j) * w (t+j) := Nat.mul_le_mul_right _ comb
      _ = binom n j * w t * t := by rw [Nat.mul_assoc,← eq]; ac_rfl
  next => exact Nat.zero_le _

theorem one_step (ok : Weights p L w) (n t : Nat) (hp : n+1≤p) (hn : 1≤n) :
    step (n+1) w t ≤ 2^n*w t := by
  unfold step
  by_cases z : t=0
  · subst t
    let f := fun j => binom (n+1) j * L
    have rest : ∀ i, i<n+1 → term w (n+1) 0 (i+1) ≤ f (i+1) := by
      intro i hi
      have h := ok.positive (i+1) (by omega) (by omega)
      have small := Nat.le_mul_of_pos_left (w (i+1)) (show 0<i+1 by omega)
      simp only [term,Nat.zero_add,if_pos (show i+1≤n+1 by omega),f]
      exact Nat.mul_le_mul_left _ (by omega)
    have b := mono (f:=fun i => term w (n+1) 0 (i+1))
      (g:=fun i => f (i+1)) (n+1) rest
    have full : total f (n+1+1) = 2^(n+1)*L :=
      (scale _ _ _).trans (by rw [sum_binom])
    rw [split] at full ⊢
    have first : f 0 = L := by simp [f,binom]
    have t0 : term w (n+1) 0 0 = 3*L := by simp [term,binom,ok.zero]
    rw [first,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm] at full
    rw [t0,ok.zero,← Nat.mul_assoc,Nat.mul_comm (2^n) 3,Nat.mul_assoc]
    have lb : 2*L ≤ 2^n*L := by
      apply Nat.mul_le_mul_right
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.pow_succ]
        have h : 0<2^n := Nat.pow_pos (by omega)
        omega
    omega
  · have b := mono (f:=term w (n+1) t) (g:=fun j => binom n j * w t) (n+1+1)
      (fun j _ => one ok n t j hp (by omega))
    rw [scale,succ (binom n) (n+1),sum_binom,empty n (n+1) (by omega),Nat.add_zero] at b
    exact b

-- foldr prepends a possible tail size, then counts all legal subsets
-- of the following groups with the final weight w at the leaf.
def mass (hs : List Nat) (w : Nat → Nat) : Nat → Nat :=
  hs.foldr step w

def cost (hs : List Nat) := (hs.map (fun h => h-1)).sum

theorem all_steps (ok : Weights p L w) (hs : List Nat)
    (legal : ∀ h ∈ hs, 2≤h ∧ h≤p) (t : Nat) :
    mass hs w t ≤ 2^(cost hs)*w t := by
  induction hs generalizing t with
  | nil => simp [mass,cost]
  | cons h hs ih =>
    have top := legal h (by simp)
    have tail : ∀ b ∈ hs, 2≤b ∧ b≤p := fun b hb => legal b (by simp [hb])
    let c := 2^(cost hs)
    have cmp : ∀ j, j<h+1 →
        term (mass hs w) h t j ≤ term w h t j * c := by
      intro j _
      unfold term
      split
      · rw [Nat.mul_assoc,Nat.mul_comm (w (t+j))]
        exact Nat.mul_le_mul_left _ (ih tail _)
      · simp
    have le := mono (f:=term (mass hs w) h t) (g:=fun j => term w h t j*c) _ cmp
    rw [scale] at le
    have paid : step h w t ≤ 2^(h-1)*w t := by
      cases h with
      | zero => omega
      | succ n => exact one_step ok _ _ top.2 (by omega)
    have eq : cost (h::hs) = (h-1)+cost hs := rfl
    rw [eq,Nat.pow_add]
    exact Nat.le_trans le (Nat.le_trans (Nat.mul_le_mul_right c paid)
      (by dsimp [c]; rw [Nat.mul_right_comm]; exact Nat.le_refl _))

theorem trace_bound (ok : Weights p L w) (hs : List Nat)
    (legal : ∀ h ∈ hs, 2≤h ∧ h≤p) :
    mass hs w 0 ≤ 2^(cost hs)*(3*L) := by
  simpa only [ok.zero] using all_steps ok hs legal 0

#print axioms adjacent
#print axioms sum_binom
#print axioms one_step
#print axioms trace_bound
end Traces
