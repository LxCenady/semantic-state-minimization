import Std

/- Integer edge counts under deletion of adjacent inverse steps.
   A track projects signed edges of a graph to two different edges.
   This projection has at most one nonzero component per step. -/
namespace Periods

structure Step where
  x : Int
  y : Int
  disjoint : x*y=0

def inv (a : Step) : Step :=
  ⟨-a.x,-a.y,by rw [Int.neg_mul,Int.mul_neg,a.disjoint]; rfl⟩

abbrev Walk := List Step

def sx : Walk → Int
  | [] => 0
  | a::w => a.x + sx w

def sy : Walk → Int
  | [] => 0
  | a::w => a.y + sy w

def cross : Walk → Int
  | [] => 0
  | a::w => a.x * sy w + cross w

theorem catX (a b : Walk) : sx (a++b) = sx a + sx b := by
  induction a with
  | nil => simp [sx]
  | cons t a ih => simp [sx,ih,Int.add_assoc]

theorem catY (a b : Walk) : sy (a++b) = sy a + sy b := by
  induction a with
  | nil => simp [sy]
  | cons t a ih => simp [sy,ih,Int.add_assoc]

theorem catCross (a b : Walk) :
    cross (a++b) = cross a + cross b + sx a * sy b := by
  induction a with
  | nil => simp [sx,cross]
  | cons t a ih =>
    simp only [List.cons_append,cross,catY,ih,sx,Int.mul_add,Int.add_mul]
    omega

inductive Red : Walk → Walk → Prop where
  | stay (w : Walk) : Red w w
  | cancel (t : Step) (w : Walk) : Red (t :: inv t :: w) w
  | prepend (a : Walk) {u v : Walk} : Red u v → Red (a++u) (a++v)
  | flip {u v : Walk} : Red u v → Red v u
  | join {u v w : Walk} : Red u v → Red v w → Red u w

theorem preserve {u v : Walk} (h : Red u v) :
    sx u = sx v ∧ sy u = sy v ∧ cross u = cross v := by
  induction h with
  | stay => simp
  | cancel t w =>
    simp only [cross,sx,sy,inv,Int.mul_add,Int.mul_neg,Int.neg_mul,t.disjoint]
    omega
  | prepend a _ ih =>
    simp only [catX,catY,catCross,ih.1,ih.2.1,ih.2.2,and_self]
  | flip _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | join _ _ i j =>
    exact ⟨i.1.trans j.1,i.2.1.trans j.2.1,i.2.2.trans j.2.2⟩

theorem commute {a b : Walk} (h : Red (a++b) (b++a)) :
    sx a * sy b = sx b * sy a := by
  have eq := (preserve h).2.2
  rw [catCross,catCross] at eq
  omega

-- A signed product along a single edge is measured as two natural
-- multiplicities. Summation must be tight in each edge separately.
def net (a : Nat × Nat) := a.1-a.2+(a.2-a.1)
def uses (a : Nat × Nat) := a.1+a.2

theorem point (a : Nat × Nat) : net a ≤ uses a := by
  unfold net uses
  omega

theorem length_bound (w : List (Nat × Nat)) :
    (w.map net).sum ≤ (w.map uses).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (point a) ih

theorem no_cancellation (w : List (Nat × Nat))
    (exactLen : (w.map net).sum = (w.map uses).sum) :
    ∀ z ∈ w, z.1 = 0 ∨ z.2 = 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons] at exactLen
    have h := length_bound w
    have g := point a
    intro z hz
    cases List.mem_cons.mp hz with
    | inl e =>
      subst z
      have sat : net a = uses a := by omega
      unfold net uses at sat
      omega
    | inr m => exact ih (by omega) z m

theorem saturation (m L : Nat) (pos : 0<m) (turn : 4≤L)
    (w : List (Nat × Nat))
    (diag : (w.map net).sum = (2*m)*L)
    (budget : (w.map uses).sum = 8*m) :
    L=4 ∧ ∀ z ∈ w, z.1=0 ∨ z.2=0 := by
  have h := length_bound w
  have eq : 8*m = 2*m*4 := by omega
  have ub : L ≤ 4 := Nat.le_of_mul_le_mul_left (by omega : (2*m)*L ≤ 2*m*4) (by omega)
  have top : L=4 := by omega
  rw [top] at diag
  exact ⟨top,no_cancellation w (by omega)⟩

#print axioms catCross
#print axioms preserve
#print axioms commute
#print axioms no_cancellation
#print axioms saturation
end Periods
