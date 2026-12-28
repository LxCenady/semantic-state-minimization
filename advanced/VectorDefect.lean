import Certificates
import CycleDefect
import FixedMatrix

/-! The vector part of Lemma 4. A cycle means a closed directed walk
in the ordered-pair graph. Its reward is the difference of the two path sums. -/
namespace SSM.VectorDefect
noncomputable section
open SSM.CycleDefect SSM.Certificates SSM.RationalKernel SSM.FixedMatrix
open scoped Classical BigOperators
variable {Q A : Type} {d : ℕ} (step : Q → A → Q)
    (w : Q → A → Fin d → ℤ) (o : Q)

def path (p : Q) : List A → Fin d → ℚ
  | [] => 0
  | a::s => asRat d (w p a) + path (step p a) s

def D : Submodule ℚ (Fin d → ℚ) :=
  Submodule.span ℚ {z | ∃ (p : Q × Q) (s : List A), run (pairStep step) p s = p ∧
    path step w p.1 s - path step w p.2 s = z}

def Bounded (u : Fin d → ℚ) : Prop :=
  ∃ C : ℚ, ∀ x y, |form u (path step w o (x++y)) - form u (path step w o x)
    - form u (path step w o y)| ≤ C

def weight (v : Fin d → ℤ) (p : Q) (a : A) : ℤ := ∑ i, v i * w p a i

theorem scaled (u : Fin d → ℚ) (v : Fin d → ℤ) (b : ℕ) (hv : asRat d v = (b : ℚ) • u)
    (p : Q) (s : List A) :
    (score step (weight w v) p s : ℚ) = (b : ℚ) * form u (path step w p s) := by
  induction s generalizing p with
  | nil => simp [score,path]
  | cons a s ih =>
    rw [score,Int.cast_add,ih,path,map_add,mul_add]
    congr 1
    unfold weight
    rw [Int.cast_sum]
    change _ = (b : ℚ) * ∑ i, u i * (w p a i : ℚ)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : (v i : ℚ) = (b:ℚ) * u i := congrFun hv i
    rw [Int.cast_mul,h,mul_assoc]

theorem bounded_iff (u : Fin d → ℚ) (v : Fin d → ℤ) (b : ℕ)
    (hb : b ≠ 0) (hv : asRat d v = (b : ℚ) • u) :
    Bounded step w o u ↔ DefectBounded step (weight w v) o := by
  have pos : (0:ℚ) < b := by positivity
  let z (x y : List A) := score step (weight w v) o (x++y) -
    score step (weight w v) o x - score step (weight w v) o y
  have e (x y) : |(z x y : ℚ)| = (b : ℚ) * |form u (path step w o (x++y)) -
      form u (path step w o x) - form u (path step w o y)| := by
    simp only [z,Int.cast_sub,scaled step w u v b hv,← mul_sub,abs_mul,abs_of_pos pos]
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨N,hN⟩ := exists_nat_gt ((b:ℚ) * C)
    refine ⟨N,fun x y => ?_⟩
    have le : |(z x y : ℚ)| ≤ N := by
      rw [e]
      exact (mul_le_mul_of_nonneg_left (h x y) pos.le).trans hN.le
    have hz : |z x y| ≤ (N:ℤ) := by exact_mod_cast le
    exact abs_le.mp hz
  · rintro ⟨N,h⟩
    refine ⟨N/(b:ℚ),fun x y => ?_⟩
    have hz : |z x y| ≤ (N:ℤ) := abs_le.mpr (h x y)
    rw [le_div_iff₀ pos,mul_comm,← e]
    exact_mod_cast hz

theorem cycles_iff (u : Fin d → ℚ) (v : Fin d → ℤ) (b : ℕ)
    (hb : b ≠ 0) (hv : asRat d v = (b : ℚ) • u) :
    AllCyclesZero (pairStep step) (pairWeight (weight w v)) ↔
      D step w ≤ LinearMap.ker (form u) := by
  have eq (p : Q × Q) (s : List A) :
      score (pairStep step) (pairWeight (weight w v)) p s = 0 ↔
        form u (path step w p.1 s - path step w p.2 s) = 0 := by
    rw [pair_score,← Int.cast_eq_zero (α:=ℚ),Int.cast_sub,
      scaled step w u v b hv,scaled step w u v b hv,← mul_sub,map_sub]
    simp [hb]
  unfold D
  rw [Submodule.span_le]
  constructor
  · rintro ok _ ⟨p,s,closed,rfl⟩
    exact (eq p s).mp (ok p s closed)
  · intro ok p s closed
    exact (eq p s).mpr (ok ⟨p,s,closed,rfl⟩)

theorem run_fold (p : Q) (s : List A) : run step p s = s.foldl step p := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => exact ih _

/-- All finite dimensions, every rational row, every pair of words. -/
theorem bounded_iff_annihilates [Fintype Q] [Fintype A]
    (conn : Connected step) (u : Fin d → ℚ) :
    Bounded step w o u ↔ D step w ≤ LinearMap.ker (form u) := by
  obtain ⟨b,hb,v,hv⟩ := clear_denominators d u
  rw [bounded_iff step w o u v b hb hv,← cycles_iff step w u v b hb hv]
  let r := pairWeight (weight w v)
  let B := Finset.univ.sup (fun t : (Q × Q) × A => (r t.1 t.2).natAbs)
  apply defect_iff_pair_cycles step (weight w v) o Finset.univ.toList (by simp) B
  · intro p a
    have h : (r p a).natAbs ≤ B :=
      Finset.le_sup (f:=fun t : (Q × Q) × A => (r t.1 t.2).natAbs) (Finset.mem_univ (p,a))
    change -(B:ℤ) ≤ r p a ∧ r p a ≤ (B:ℤ)
    omega
  · intro p
    obtain ⟨s,hs⟩ := conn o p
    exact ⟨s,(run_fold step o s).trans hs⟩

end
end SSM.VectorDefect
#print axioms SSM.VectorDefect.bounded_iff_annihilates
