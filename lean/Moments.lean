import Std

/- An independent contribution of each zero to a block's age register.
   The recurrence adds one unit to the age for each subsequent letter.
   The identities below use no multiplication tests at readout time. -/
namespace Moments

def mass : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, t => mass n t + (t+n)

theorem shift (n t k : Nat) : mass n (t+k) = mass n t + n*k := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass,mass,ih,Nat.succ_mul]; omega

structure Pair where
  count : Nat
  age : Nat

def tick (p : Pair) (b : Bool) : Pair :=
  ⟨p.count + if b then 1 else 0, p.age+p.count⟩

def repeatBit (b : Bool) (p : Pair) : Nat → Pair
  | 0 => p
  | n+1 => tick (repeatBit b p n) b

theorem passive (p : Pair) (n : Nat) :
    repeatBit false p n = ⟨p.count,p.age+p.count*n⟩ := by
  induction n with
  | zero => simp [repeatBit]
  | succ n ih => simp [repeatBit,ih,tick,Nat.mul_succ,Nat.add_assoc]

theorem active (n : Nat) :
    repeatBit true ⟨0,0⟩ n = ⟨n,mass n 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatBit,ih,tick,mass]

theorem contribution (pre n tail : Nat) :
    repeatBit false
      (repeatBit true (repeatBit false ⟨0,0⟩ pre) n) tail = ⟨n,mass n tail⟩ := by
  rw [passive,passive]
  simp only [Nat.zero_mul,Nat.zero_add,active]
  have h := shift n 0 tail
  rw [Nat.zero_add] at h
  rw [h]

-- Adjacent equal zero runs, each followed by one separator.
theorem square (x t : Nat) :
    mass x (t+(x+1)) = mass x t + x + x*x := by
  rw [shift,Nat.mul_add,Nat.mul_one]
  omega

-- Four consecutive runs x, y, x, x. Parameter t is the number of symbols
-- strictly after the last zero run, counting its closing separator.
theorem product (x y t : Nat) :
    mass x (t+(x+1)+(x+y+2)) + mass x t =
      2*mass x (t+(x+1)) + x + x*y := by
  rw [shift x (t+(x+1)),square,Nat.mul_add,Nat.mul_add]
  omega

#print axioms contribution
#print axioms square
#print axioms product
end Moments
