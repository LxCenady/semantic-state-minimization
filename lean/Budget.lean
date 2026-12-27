import Std

/- Local activation inequalities and their aggregation.
   The string-to-score identities in the note are separate obligations. -/
namespace Budget

def bit (b : Bool) : Nat := if b then 1 else 0

structure Four where
  a : Bool
  c : Bool
  d : Bool
  b : Bool

def fourCount (v : Four) := bit v.a + bit v.c + bit v.d + bit v.b
def bonus (v : Four) := bit (v.a && v.c) + bit (v.c && v.d) + bit (v.d && v.b)

theorem fourLocal (v : Four) :
    4 * bonus v ≤ 3 * fourCount v ∧
    (4 * bonus v = 3 * fourCount v ↔ fourCount v = 0 ∨ fourCount v = 4) := by
  rcases v with ⟨a,c,d,b⟩
  cases a <;> cases c <;> cases d <;> cases b <;> decide

structure Three where
  a : Bool
  bridge : Bool
  b : Bool
  omitA : Bool
  omitB : Bool

def threeCount (v : Three) := bit v.a + bit v.bridge + bit v.b
def omitted (v : Three) := bit v.omitA + bit v.omitB

def valid (v : Three) :=
  (v.omitA = true → v.a && v.bridge) ∧ (v.omitB = true → v.bridge && v.b)

theorem threeLocal (v : Three) (ok : valid v) :
    3 * omitted v ≤ 2 * threeCount v ∧
    (3 * omitted v = 2 * threeCount v ↔
      threeCount v = 0 ∨ (threeCount v = 3 ∧ omitted v = 2)) := by
  rcases v with ⟨a,m,b,p,q⟩
  cases a <;> cases m <;> cases b <;> cases p <;> cases q <;>
    simp_all [valid, omitted, threeCount, bit]

theorem tightSum {α : Type} (u v : α → Nat) (xs : List α)
    (bound : ∀ x ∈ xs, u x ≤ v x) :
    (xs.map u).sum ≤ (xs.map v).sum ∧
    ((xs.map u).sum = (xs.map v).sum → ∀ x ∈ xs, u x = v x) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := bound a (by simp)
    obtain ⟨le,eq⟩ := ih (fun x h => bound x (by simp [h]))
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro tie x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · exact eq (by omega) x hm

-- Missing a mandatory middle pair cannot reach the target.
theorem forceMiddle (p R h C : Nat)
    (few : p ≤ 2) (large : C ≥ R + 5*h + 3) :
    p*C + (4*h+3-p)*(R+2) < 3*C + (4*h)*R + 3*h := by
  have fill : 4*h+3-p = 4*h+(3-p) := by omega
  rw [fill,Nat.add_mul (4*h),Nat.mul_add (4*h)]
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp with rfl | rfl | rfl <;> simp <;> omega

-- t intended words, e other words, b adjacent pairs, c lost gains.
theorem fourTight (R h t e b c : Nat)
    (big : 4 ≤ R) (capacity : t+e ≤ 4*h) (edges : 4*b ≤ 3*t)
    (target : R*(4*h)+3*h+c ≤ R*t+b+3*e) :
    t = 4*h ∧ e = 0 ∧ b = 3*h ∧ c = 0 := by
  have a := Nat.mul_le_mul_right (4*h-t) big
  rw [Nat.mul_sub R] at a
  have upper := Nat.mul_le_mul_left R (show t ≤ 4*h by omega)
  omega

-- a/d is a positive rational refund. Each of the e other words costs ≥2.
theorem threeTight (R h t e z a d : Nat)
    (big : 3 ≤ R) (pos : 0 < a) (unit : a ≤ d)
    (rebates : 3*z ≤ 2*t)
    (capacity : d*(2*(t+e)) + a*(2*h) ≤ d*(6*h) + a*z)
    (target : R*(3*h) ≤ R*t+2*e) :
    t = 3*h ∧ e = 0 ∧ z = 2*h := by
  have scaled := Nat.mul_le_mul_left a rebates
  have dw : 0 < d := by omega
  have main : t+e ≤ 3*h := by
    apply Nat.le_of_not_gt
    intro excess
    have ds := Nat.mul_lt_mul_of_pos_left excess dw
    have asD := Nat.mul_le_mul_right (t+e-3*h) unit
    simp only [Nat.mul_sub, Nat.mul_add, Nat.mul_left_comm a 3, Nat.mul_left_comm a 2,
      Nat.mul_left_comm d 3, Nat.mul_left_comm d 2, Nat.mul_left_comm d 6] at asD ds scaled capacity
    omega
  have lower := Nat.mul_le_mul_right (3*h-t) big
  rw [Nat.mul_sub R] at lower
  have full : t = 3*h := by omega
  have noextra : e = 0 := by omega
  subst t e
  have same : d*(2*(3*h+0)) = d*(6*h) := congrArg (d * ·) (by omega)
  have zle : z ≤ 2*h := by omega
  have zge : 2*h ≤ z := by
    apply Nat.le_of_not_gt
    intro bad
    have lt := Nat.mul_lt_mul_of_pos_left bad pos
    omega
  omega

#print axioms fourLocal
#print axioms threeLocal
#print axioms tightSum
#print axioms forceMiddle
#print axioms fourTight
#print axioms threeTight
end Budget
