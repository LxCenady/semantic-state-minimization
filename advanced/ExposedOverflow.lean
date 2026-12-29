import ExposedMixture

/-! The finite overflow mechanism. All comparisons use the integer
numerators of the mixtures, so there is no rounding of reduced costs. -/
namespace SSM.Exposed.System.Mix
noncomputable section
open scoped Classical
open Finset SSM.CycleDefect Separation
variable {Q A J : Type} {d : System Q A J} {L : Finset J} {i : J}
    (m : d.Mix L i)

def charge (p : Q) (a : A) := (-(d.combination L i m.weights m.potential (p,a))).toNat

def spent (p : Q) : List A → ℕ
  | [] => 0
  | a::w => m.charge p a + spent (d.step p a) w

theorem spent_append (p : Q) (v w : List A) :
    m.spent p (v++w) = m.spent p v + m.spent (run d.step p v) w := by
  induction v generalizing p with
  | nil => simp [spent,run]
  | cons a v ih => rw [List.cons_append,spent,ih,spent,run,add_assoc]

theorem telescope (p : Q) (w : List A) :
    (m.spent p w:ℤ) =
    (∑ j ∈ L, (m.weights j:ℤ) * (d.total p w j-d.total p w i)) +
      m.potential p - m.potential (run d.step p w) := by
  induction w generalizing p with
  | nil => simp [total,spent,score,run]
  | cons a w ih =>
    rw [spent,Nat.cast_add,ih,charge,Int.toNat_of_nonneg (neg_nonneg.mpr (m.reduced _)),
      combination,run]
    have h (j) : d.total p (a::w) j - d.total p (a::w) i =
        -d.gain i j (p,a) + (d.total (d.step p a) w j - d.total (d.step p a) w i) := by
      simp only [total,score,gain]
      ring
    simp only [h,mul_add,mul_neg,sum_add_distrib,sum_neg_distrib]
    ring

variable [Fintype Q]

def limit := univ.sup fun q => (m.potential d.o - m.potential q).toNat
abbrev Counter := Fin (m.limit+2)
def keep (n : ℕ) : m.Counter :=
  ⟨min n (m.limit+1),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem keep_step (n v : ℕ) : m.keep ((m.keep n).val+v) = m.keep (n+v) := by
  apply Fin.ext
  simp only [keep]
  omega

def save (w : List A) := m.keep (m.spent d.o w)

theorem save_step (w : List A) (a : A) :
    m.save (w++[a]) = m.keep ((m.save w).val + m.charge (run d.step d.o w) a) := by
  simp only [save,spent_append,spent,add_zero,keep_step]

/-- This applies to nonclosed input words as well as loops. -/
theorem winner_safe (w : List A) (win : Wins (d.total d.o w) i) :
    m.spent d.o w ≤ m.limit := by
  have le : (∑ j ∈ L, (m.weights j:ℤ) * (d.total d.o w j-d.total d.o w i)) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg _)
      (sub_nonpos.mpr (win j))
  have cap : (m.potential d.o - m.potential (run d.step d.o w)).toNat ≤ m.limit :=
    le_sup (f:=fun q => (m.potential d.o - m.potential q).toNat) (mem_univ _)
  have e := m.telescope d.o w
  omega

theorem recover {x y : List A} {c : ℤ}
    (same : m.save x = m.save y)
    (state : run d.step d.o x = run d.step d.o y)
    (profile : ∀ j ∈ L, d.total d.o x j = d.total d.o y j + c)
    (safe : m.spent d.o x ≤ m.limit) :
    d.total d.o x i = d.total d.o y i + c := by
  have eq := congrArg Fin.val same
  simp only [save,keep] at eq
  have e : m.spent d.o x = m.spent d.o y := by omega
  have h := m.telescope d.o x
  rw [e,state,m.telescope] at h
  have zero :
      ∑ j ∈ L, ((m.weights j:ℤ)*(d.total d.o x j-d.total d.o x i) -
                 (m.weights j:ℤ)*(d.total d.o y j-d.total d.o y i)) = 0 := by
    rw [sum_sub_distrib]
    omega
  have out : ((∑ j ∈ L, m.weights j:ℕ):ℤ)*(d.total d.o y i+c-d.total d.o x i) = 0 := by
    rw [Nat.cast_sum,sum_mul,← zero]
    refine sum_congr rfl ?_
    intro j hj
    rw [profile j hj]
    ring
  have pos : (0:ℤ) < ↑(∑ j ∈ L, m.weights j) := by exact_mod_cast m.positive
  have := (mul_eq_zero.mp out).resolve_left (ne_of_gt pos)
  omega

end
end SSM.Exposed.System.Mix
#print axioms SSM.Exposed.System.Mix.winner_safe
#print axioms SSM.Exposed.System.Mix.recover
