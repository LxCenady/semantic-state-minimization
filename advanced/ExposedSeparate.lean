import ExposedTie

/-! Uniform linear-size common suffixes separating values or winners.
The hypotheses on representatives here refer only to actual rooted loops. -/
namespace SSM.Exposed
noncomputable section
open scoped Classical
open Separation Finset
variable {Q A J : Type}

def Different (f g : J → ℤ) := ∀ i j, Wins f i → Wins g j → f i ≠ g j
def DisjointWinners (f g : J → ℤ) := ∀ i, Wins f i → ¬Wins g i

namespace System
variable (d : System Q A J)

def Represents (i : J) := ∃ w : d.Loop, w.Rich ∧ Wins w.val i ∧
  ∀ j, w.val j = w.val i → ∀ x : d.Loop, x.val j = x.val i

variable {d}
namespace Loop

def slope (x y : d.Loop) (i : J) := x.val i - y.val i

def outcome (x z : d.Loop) := ((x.join x).join z).val

def Test (C : ℕ) (R : (J → ℤ) → (J → ℤ) → Prop) (x y : d.Loop) :=
  ∃ z : d.Loop, z.word.length ≤ (1+x.word.length+y.word.length)*C ∧
    R (x.outcome z) (y.outcome z)

theorem Test.mono {C D : ℕ} (le : C ≤ D) {R : (J → ℤ) → (J → ℤ) → Prop}
    {x y : d.Loop} (h : x.Test C R y) : x.Test D R y := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨z,hz.trans (Nat.mul_le_mul_left _ le),e⟩

theorem outer (x y z w : d.Loop) (T : ℕ) (suffix : ∀ i, z.val i = T*w.val i-x.val i-y.val i) :
    (∀ i, x.outcome z i = T*w.val i+x.slope y i) ∧
    (∀ i, y.outcome z i = T*w.val i-x.slope y i) := by
  constructor <;> intro i <;> simp only [outcome,join_val,suffix,slope] <;> ring

variable [Fintype Q] [Fintype A]

theorem decision_test {z : d.Loop} (rich : z.Rich) {a b : J}
    (ha : Wins z.val a) (hb : Wins z.val b) :
    ∃ C, ∀ x y : d.Loop, x.slope y a ≠ x.slope y b → x.Test C DisjointWinners y := by
  obtain ⟨C,hC⟩ := rich.suffix
  refine ⟨C,?_⟩
  intro x y diff
  let T := 1+x.word.length+y.word.length
  obtain ⟨w,len,e⟩ := hC x y T (by unfold T; omega)
  obtain ⟨l,r⟩ := outer x y w z T e
  exact ⟨w,len,Separation.disjoint (center:=fun i => T*z.val i) l r
    (fun i => mul_le_mul_of_nonneg_left (ha i) (Int.ofNat_nonneg T))
    (fun i => mul_le_mul_of_nonneg_left (hb i) (Int.ofNat_nonneg T)) diff⟩

end Loop

variable [Fintype Q] [Fintype A] [Fintype J] (d)

def magnitude := univ.sup fun t : (Q × A) × J => (d.weight t.1.1 t.1.2 t.2).natAbs

theorem bounded (p : Q) (w : List A) (i : J) :
    (d.total p w i).natAbs ≤ w.length*d.magnitude := by
  induction w generalizing p with
  | nil => simp [total,CycleDefect.score]
  | cons a w ih =>
    have h : (d.weight p a i).natAbs ≤ d.magnitude :=
      le_sup (f:=fun t : (Q × A) × J => (d.weight t.1.1 t.1.2 t.2).natAbs)
        (mem_univ ((p,a),i))
    change (d.weight p a i + d.total (d.step p a) w i).natAbs ≤ _
    rw [List.length_cons,Nat.succ_mul,add_comm _ d.magnitude]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h (ih _))

variable {d}

theorem slope_bound (x y : d.Loop) (i : J) :
    (x.slope y i).natAbs ≤ (1+x.word.length+y.word.length)*d.magnitude := by
  have a : (x.val i).natAbs ≤ x.word.length*d.magnitude := d.bounded _ _ _
  have b : (y.val i).natAbs ≤ y.word.length*d.magnitude := d.bounded _ _ _
  unfold Loop.slope
  rw [add_mul,add_mul,one_mul]
  omega

theorem value_test {a : J} (rep : d.Represents a) :
    ∃ C, ∀ x y : d.Loop, x.slope y a ≠ 0 → x.Test C Different y := by
  obtain ⟨w,rich,ha,classes⟩ := rep
  obtain ⟨C,hC⟩ := rich.suffix
  refine ⟨(2*d.magnitude+1)*C,?_⟩
  intro x y diff
  let m := 1+x.word.length+y.word.length
  let T := m*(2*d.magnitude+1)
  have eq : T = 2*(m*d.magnitude)+m := by unfold T; ring
  have hm : x.word.length+y.word.length < m := by unfold m; omega
  obtain ⟨z,len,e⟩ := hC x y T (by omega)
  obtain ⟨l,r⟩ := Loop.outer x y z w T e
  let center (i : J) := T*w.val i
  have strict (j : J) : center j = center a ∧ x.slope y j = x.slope y a ∨
      center j + (x.slope y j).natAbs < center a - (x.slope y a).natAbs := by
    rcases (ha j).eq_or_lt with h|h
    · exact Or.inl ⟨by simp [center,h],by simp [Loop.slope,classes j h]⟩
    · have h1 := mul_le_mul_of_nonneg_left (show w.val j + 1 ≤ w.val a from h)
        (Int.ofNat_nonneg T)
      rw [mul_add,mul_one] at h1
      have h2 : (x.slope y j).natAbs ≤ m*d.magnitude := slope_bound _ _ _
      have h3 : (x.slope y a).natAbs ≤ m*d.magnitude := slope_bound _ _ _
      right
      unfold center
      omega
  obtain ⟨ha,hb,ne⟩ := differentValue l r strict diff
  refine ⟨z,?_,fun i j wi wj => ?_⟩
  · rw [← mul_assoc]
    exact len
  · rwa [le_antisymm (ha i) (wi a),le_antisymm (hb j) (wj a)]

/-- Finite choices make the constants independent of the history pair. -/
theorem uniform (P : J → Prop) (R : J → ℕ → Prop)
    (h : ∀ j, P j → ∃ C, R j C) :
    ∃ B, ∀ j, P j → ∃ C ≤ B, R j C := by
  have all (j : J) : ∃ C, P j → R j C := by
    by_cases e : P j
    · obtain ⟨C,t⟩ := h j e
      exact ⟨C,fun _ => t⟩
    · exact ⟨0,fun c => (e c).elim⟩
  choose f hf using all
  exact ⟨univ.sup f,fun j p => ⟨_,le_sup (f:=f) (mem_univ j),hf j p⟩⟩

variable (d)

theorem separate_values :
    ∃ C, ∀ (x y : d.Loop) (a : J), d.Represents a → x.val a ≠ y.val a →
      x.Test C Different y := by
  obtain ⟨B,all⟩ := uniform d.Represents
    (fun a C => ∀ x y : d.Loop, x.slope y a ≠ 0 → x.Test C Different y)
    (fun _ => value_test)
  refine ⟨B,?_⟩
  intro x y a rep diff
  obtain ⟨C,le,h⟩ := all a rep
  exact Loop.Test.mono le (h _ _ (sub_ne_zero.mpr diff))

theorem separate_decisions :
    ∃ C, ∀ (x y : d.Loop) (a b : J), d.Represents a → d.Represents b →
      x.val a - x.val b ≠ y.val a - y.val b → x.Test C DisjointWinners y := by
  let active (p : J × J) := ∃ z : d.Loop, z.Rich ∧ Wins z.val p.1 ∧ Wins z.val p.2
  let test (p : J × J) (C : ℕ) := ∀ x y : d.Loop, x.slope y p.1 ≠ x.slope y p.2 →
    x.Test C DisjointWinners y
  have ex (p) (h : active p) : ∃ C, test p C := by
    obtain ⟨_,rich,a,b⟩ := h
    exact Loop.decision_test rich a b
  obtain ⟨B,all⟩ := uniform active test ex
  refine ⟨B,?_⟩
  intro x y a b ha hb diff
  obtain ⟨u,ru,wu,_⟩ := ha
  obtain ⟨v,rv,wv,_⟩ := hb
  have ne : x.slope y a ≠ x.slope y b := by unfold Loop.slope; omega
  obtain ⟨z,i,j,rich,wi,wj,e⟩ := Loop.tie (x.slope y) u v ru rv a b wu wv ne
  obtain ⟨C,le,h⟩ := all (i,j) ⟨z,rich,wi,wj⟩
  exact Loop.Test.mono le (h x y e)

end System
end
end SSM.Exposed
#print axioms SSM.Exposed.System.separate_values
#print axioms SSM.Exposed.System.separate_decisions
