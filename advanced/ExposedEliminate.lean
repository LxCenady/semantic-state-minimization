import Mathlib.Tactic
import RationalKernel

/-! A finite integer alternative for Proposition 5. Given rows
a·x ≥ b with integer a and natural b, either a rational solution
exists or elimination produces a row 0 ≥ b with b positive. An arbitrary
invariant closed under nonnegative integral combinations is preserved. -/
namespace SSM.Exposed.Elim
noncomputable section
open scoped Classical
open Finset
variable {E : Type}

abbrev Row (E : Type) := (E → ℤ) × ℕ

def add (m n : ℕ) (r s : Row E) : Row E :=
  (fun i => (m:ℤ)*r.1 i + (n:ℤ)*s.1 i, m*r.2+n*s.2)

def Preserved (P : Row E → Prop) :=
  ∀ m n r s, P r → P s → P (add m n r s)

def sumAt (V : Finset E) (x : E → ℚ) (r : Row E) :=
  ∑ i ∈ V, (r.1 i:ℚ)*x i

def need (V : Finset E) (x : E → ℚ) (r : Row E) : ℚ := r.2 - sumAt V x r

theorem need_add (V : Finset E) (x : E → ℚ) (m n : ℕ) (r s : Row E) :
    need V x (add m n r s) = m*need V x r + n*need V x s := by
  unfold need sumAt
  simp only [add,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

def eliminate (i : E) (r s : Row E) := add (-s.1 i).toNat (r.1 i).toNat r s

def project (i : E) (F : Finset (Row E)) :=
  (F.filter fun r => r.1 i = 0) ∪
  ((F.filter fun r => 0 < r.1 i) ×ˢ (F.filter fun r => r.1 i < 0)).image
    (fun rs => eliminate i rs.1 rs.2)

theorem projected {i : E} {F : Finset (Row E)} {r : Row E} (h : r ∈ project i F) :
    (r ∈ F ∧ r.1 i = 0) ∨
    ∃ a ∈ F, ∃ b ∈ F, 0 < a.1 i ∧ b.1 i < 0 ∧ eliminate i a b = r := by
  rcases mem_union.mp h with l|e
  · exact Or.inl (mem_filter.mp l)
  obtain ⟨⟨a,b⟩,h,e⟩ := mem_image.mp e
  obtain ⟨u,v⟩ := mem_product.mp h
  exact Or.inr ⟨a,(mem_filter.mp u).1,b,(mem_filter.mp v).1,
    (mem_filter.mp u).2,(mem_filter.mp v).2,e⟩

theorem supported {i : E} {V : Finset E} {F : Finset (Row E)}
    (support : ∀ r ∈ F, ∀ j ∉ insert i V, r.1 j = 0) :
    ∀ r ∈ project i F, ∀ j ∉ V, r.1 j = 0 := by
  intro r hr j hj
  rcases projected hr with ⟨h,e⟩|⟨a,ha,b,hb,l,u,rfl⟩
  · by_cases e' : j = i
    · rwa [e']
    exact support _ h _ (by simp [hj,e'])
  · by_cases e' : j = i
    · subst j
      simp only [eliminate,add,Int.toNat_of_nonneg (neg_nonneg.mpr u.le),
        Int.toNat_of_nonneg l.le]
      ring
    have out : j ∉ insert i V := by simp [hj,e']
    simp [eliminate,add,support _ ha _ out,support _ hb _ out]

theorem extend {V : Finset E} {i : E} {F : Finset (Row E)} {x : E → ℚ}
    (fresh : i ∉ V) (ok : ∀ r ∈ project i F, (r.2:ℚ) ≤ sumAt V x r) :
    ∃ y, ∀ r ∈ F, (r.2:ℚ) ≤ sumAt (insert i V) y r := by
  let L := F.filter fun r => 0 < r.1 i
  let U := F.filter fun r => r.1 i < 0
  let ratio (r : Row E) := need V x r / (r.1 i:ℚ)
  have compat (a : Row E) (ha : a ∈ L) (b : Row E) (hb : b ∈ U) :
      ratio a ≤ ratio b := by
    have l := (mem_filter.mp ha).2
    have u := (mem_filter.mp hb).2
    have h : need V x (eliminate i a b) ≤ 0 :=
      sub_nonpos.mpr (ok _ (mem_union_right _ (mem_image.mpr
        ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)))
    rw [eliminate,need_add] at h
    have l' : (0:ℚ) < a.1 i := by exact_mod_cast l
    have u' : (b.1 i:ℚ) < 0 := by exact_mod_cast u
    have eq1 : (((-b.1 i).toNat:ℕ):ℚ) = -(b.1 i:ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr u.le))
    have eq2 : ((a.1 i).toNat:ℚ) = (a.1 i:ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg l.le)
    rw [eq1,eq2] at h
    unfold ratio
    rw [div_le_iff₀ l',div_mul_eq_mul_div,le_div_iff_of_neg u']
    linarith
  have between : ∃ q : ℚ, (∀ a ∈ L, ratio a ≤ q) ∧ (∀ b ∈ U, q ≤ ratio b) := by
    by_cases h : L.Nonempty
    · obtain ⟨a,ha,max⟩ := exists_max_image L ratio h
      exact ⟨_,max,compat a ha⟩
    by_cases k : U.Nonempty
    · obtain ⟨b,hb,min⟩ := exists_min_image U ratio k
      exact ⟨_,fun a ha => (h ⟨a,ha⟩).elim,min⟩
    exact ⟨0,fun a ha => (h ⟨a,ha⟩).elim,fun b hb => (k ⟨b,hb⟩).elim⟩
  obtain ⟨q,low,high⟩ := between
  let y := Function.update x i q
  refine ⟨y,?_⟩
  intro r hr
  have e : sumAt (insert i V) y r = (r.1 i:ℚ)*q+sumAt V x r := by
    rw [sumAt,sum_insert fresh,show y i = q by simp [y]]
    congr 1
    refine sum_congr rfl ?_
    intro j hj
    simp [y,show j ≠ i from fun eq => fresh (eq ▸ hj)]
  rw [e]
  apply sub_le_iff_le_add.mp
  change need V x r ≤ _
  rcases lt_trichotomy (r.1 i) 0 with neg|zero|pos
  · have neg' : (r.1 i:ℚ) < 0 := by exact_mod_cast neg
    rw [mul_comm]
    exact (le_div_iff_of_neg neg').mp (high r (mem_filter.mpr ⟨hr,neg⟩))
  · rw [zero,Int.cast_zero,zero_mul]
    exact sub_nonpos.mpr (ok r (mem_union_left _ (mem_filter.mpr ⟨hr,zero⟩)))
  · have pos' : (0:ℚ) < r.1 i := by exact_mod_cast pos
    rw [mul_comm]
    exact (div_le_iff₀ pos').mp (low r (mem_filter.mpr ⟨hr,pos⟩))

theorem alternative (V : Finset E) (P : Row E → Prop) (closed : Preserved P)
    (F : Finset (Row E)) (base : ∀ r ∈ F, P r)
    (support : ∀ r ∈ F, ∀ i ∉ V, r.1 i = 0) :
    (∃ x, ∀ r ∈ F, (r.2:ℚ) ≤ sumAt V x r) ∨ (∃ n : ℕ, 0 < n ∧ P (0,n)) := by
  induction V using Finset.induction_on generalizing F with
  | empty =>
    by_cases pos : ∃ r ∈ F, 0 < r.2
    · obtain ⟨⟨a,n⟩,h,hn⟩ := pos
      have e : a = 0 := funext fun i => support _ h _ (by simp)
      subst a
      exact Or.inr ⟨n,hn,base _ h⟩
    · refine Or.inl ⟨0,?_⟩
      intro r hr
      have zero : r.2 = 0 := Nat.eq_zero_of_not_pos fun h => pos ⟨r,hr,h⟩
      simp [sumAt,zero]
  | @insert i V fresh ih =>
    have good : ∀ r ∈ project i F, P r := by
      intro r hr
      rcases projected hr with ⟨h,_⟩|⟨a,ha,b,hb,_,_,rfl⟩
      · exact base _ h
      · exact closed _ _ a b (base _ ha) (base _ hb)
    rcases ih _ good (supported support) with ⟨x,h⟩|cert
    · exact Or.inl (extend fresh h)
    · exact Or.inr cert

variable [Fintype E]

theorem integral (P : Row E → Prop) (closed : Preserved P)
    (F : Finset (Row E)) (base : ∀ r ∈ F, P r) :
    (∃ x : E → ℤ, ∀ r ∈ F, (r.2:ℤ) ≤ ∑ i, r.1 i * x i) ∨
    (∃ n : ℕ, 0 < n ∧ P (0,n)) := by
  rcases alternative univ P closed F base (by simp) with ⟨x,h⟩|cert
  swap
  · exact Or.inr cert
  let e := Fintype.equivFin E
  obtain ⟨m,ne,y,eq⟩ := RationalKernel.clear_denominators _ (fun k => x (e.symm k))
  have scaled (i : E) : (y (e i):ℚ) = m*x i := by
    have u := congrFun eq (e i)
    simpa [RationalKernel.asRat] using u
  have ge : (1:ℚ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  refine Or.inl ⟨fun i => y (e i),?_⟩
  intro r hr
  have bound : (r.2:ℚ) ≤ (∑ i, r.1 i * y (e i) : ℤ) := by
    rw [Int.cast_sum]
    simp only [Int.cast_mul,scaled]
    calc
      _ ≤ (m:ℚ)*sumAt univ x r :=
        (le_mul_of_one_le_left (Nat.cast_nonneg _) ge).trans
          (mul_le_mul_of_nonneg_left (h r hr) (Nat.cast_nonneg _))
      _ = _ := by
        rw [sumAt,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  exact_mod_cast bound

def RealOK (x : E → ℝ) (r : Row E) :=
  0 ≤ ∑ i, (r.1 i:ℝ)*x i ∧ (0 < r.2 → 0 < ∑ i, (r.1 i:ℝ)*x i)

theorem realize (F : Finset (Row E)) (x : E → ℝ) (h : ∀ r ∈ F, RealOK x r) :
    ∃ y : E → ℤ, ∀ r ∈ F, (r.2:ℤ) ≤ ∑ i, r.1 i * y i := by
  have closed : Preserved (RealOK x) := by
    intro m n r s a b
    unfold RealOK at *
    simp only [add,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
    have l := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) a.1
    have u := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) b.1
    refine ⟨add_nonneg l u,?_⟩
    intro pos
    rcases (show 0 < m*r.2 ∨ 0 < n*s.2 by omega) with p|p
    · have i : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
      have j : 0 < r.2 := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
      exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast i) (a.2 j)) u
    · have i : 0 < n := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
      have j : 0 < s.2 := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
      exact add_pos_of_nonneg_of_pos l (mul_pos (by exact_mod_cast i) (b.2 j))
  rcases integral _ closed F h with t|⟨n,pos,bad⟩
  · exact t
  · have hh := bad.2 pos
    simp at hh

end
end SSM.Exposed.Elim
#print axioms SSM.Exposed.Elim.alternative
