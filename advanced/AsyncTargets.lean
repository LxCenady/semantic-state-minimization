import Mathlib.Tactic

/-! Theorem 8. A finite family of target points and legal test inputs
for one address. The case of no interior targets is included. -/
namespace SSM.Async
noncomputable section
open scoped Classical

structure Cell where
  η : ℝ
  ε : ℝ
  rate : 0 < η
  contract : η ≤ 1
  pos : 0 < ε
  small : ε < 1/2

namespace Cell
variable (p : Cell)

def steps := ⌈(1-2*p.ε)/(2*p.η*p.ε)⌉₊
def count := 1 + p.steps
def inside := p.steps - 1

theorem denom : 0 < 2*p.η*p.ε := mul_pos (mul_pos two_pos p.rate) p.pos

theorem steps_pos : 0 < p.steps :=
  Nat.ceil_pos.mpr (div_pos (by linarith [p.small]) p.denom)

theorem count_eq : p.count = p.inside + 2 := by
  unfold count inside
  have := p.steps_pos
  omega

theorem spacing : (p.inside : ℝ) * (2*p.η*p.ε) < 1-2*p.ε := by
  apply (lt_div_iff₀ p.denom).mp
  apply Nat.lt_ceil.mp
  change p.inside < p.steps
  unfold inside
  have := p.steps_pos
  omega

def width := (1-2*p.ε) / p.inside
def mid (i : Fin p.inside) := p.ε + (i.val + (1:ℝ)/2) * p.width

theorem width_gt (h : 0 < p.inside) : 2*p.η*p.ε < p.width := by
  apply (lt_div_iff₀ (by exact_mod_cast h : (0 : ℝ) < p.inside)).mpr
  rw [mul_comm]
  exact p.spacing

theorem mid_bounds (i : Fin p.inside) :
    p.ε + p.η*p.ε < p.mid i ∧ p.mid i < 1-p.ε-p.η*p.ε := by
  have pos := p.width_gt (Nat.zero_lt_of_lt i.isLt)
  have hw : 0 < p.width := p.denom.trans pos
  have hi : (i.val : ℝ) + 1 ≤ p.inside := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right hi hw.le
  have hn : (0:ℝ) < p.inside := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have eq : (p.inside:ℝ) * p.width = 1-2*p.ε := mul_div_cancel₀ _ hn.ne'
  unfold mid
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hw.le]

theorem mid_sep {i j : Fin p.inside} (h : i < j) :
    p.mid i + 2*p.η*p.ε < p.mid j := by
  have pos := p.width_gt (Nat.zero_lt_of_lt i.isLt)
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold mid
  linarith [mul_le_mul_of_nonneg_right h' (p.denom.trans pos).le]

abbrev Target := Option (Option (Fin p.inside))

theorem card_target : Fintype.card p.Target = p.count := by
  simp [Target,count_eq]

def target : p.Target → ℝ
  | none => 0
  | some none => 1
  | some (some i) => p.mid i

def test (i : Fin p.inside) (b : Bool) : ℝ :=
  if b then p.mid i + (1-p.η)*p.ε else p.mid i - (1-p.η)*p.ε

def alphabet : Finset ℝ :=
  insert 0 (insert 1 (Finset.univ.image fun b : Fin p.inside × Bool => p.test b.1 b.2))

theorem card_alphabet : p.alphabet.card ≤ 2*p.count-2 := by
  let a := (Finset.univ.image fun b : Fin p.inside × Bool => p.test b.1 b.2)
  have h : a.card ≤ p.inside * 2 := by
    refine Finset.card_image_le.trans ?_
    simp
  have h1 := Finset.card_insert_le 1 a
  have h0 := Finset.card_insert_le 0 (insert 1 a)
  change (insert 0 (insert 1 a)).card ≤ _
  rw [count_eq]
  omega

theorem test_mem (i : Fin p.inside) (b : Bool) : p.test i b ∈ p.alphabet := by
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩

theorem alphabet_subset : (p.alphabet : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro v hv
  simp only [alphabet,Finset.mem_coe,Finset.mem_insert,Finset.mem_image] at hv
  rcases hv with rfl | rfl | ⟨⟨i,b⟩,_,rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  · obtain ⟨h1,h2⟩ := p.mid_bounds i
    have h := mul_pos p.rate p.pos
    cases b <;> simp only [test,Bool.false_eq_true,↓reduceIte,Set.mem_Icc] <;>
      constructor <;> linarith [p.pos]

/-- Holding a maximum of signed depth places the hull center in one
of these pairwise disjoint intervals. -/
def Region (c : ℝ) : p.Target → Prop
  | none => c ≤ p.ε
  | some none => 1 - p.ε ≤ c
  | some (some i) => |c - p.mid i| ≤ p.η*p.ε

theorem unique {c : ℝ} {a b : p.Target} (ha : p.Region c a) (hb : p.Region c b) :
    a = b := by
  rcases a with _|(_|i) <;> rcases b with _|(_|j) <;>
    simp only [Region,abs_le] at ha hb
  · rfl
  · linarith [p.small]
  · linarith [(p.mid_bounds j).1]
  · linarith [p.small]
  · rfl
  · linarith [(p.mid_bounds j).2]
  · linarith [(p.mid_bounds i).1]
  · linarith [(p.mid_bounds i).2]
  · rcases lt_trichotomy i j with h|rfl|h
    · linarith [p.mid_sep h]
    · rfl
    · linarith [p.mid_sep h]

end Cell

def depth (t l u : ℝ) := min (t-l) (u-t)

theorem depth_mono {t l u l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') :
    depth t l u ≤ depth t l' u' :=
  min_le_min (sub_le_sub_left hl _) (sub_le_sub_right hu _)

namespace Cell
variable (p : Cell)

def write (v x : ℝ) := (1-p.η)*x + p.η*v

/-- A single coordinate cannot improve its transported signed depth at
a joint maximum. No attainability of either hull endpoint is needed. -/
theorem forced {l u : ℝ} (ordered : l ≤ u) (diam : u-l ≤ 2*p.ε) (a : p.Target)
    (stationary : ∀ v ∈ p.alphabet,
      depth (p.target a) (p.write v l) (p.write v u) ≤ depth (p.target a) l u) :
    p.Region ((l+u)/2) a := by
  have slope := sub_nonneg.mpr p.contract
  rcases a with _|(_|i)
  · change (l+u)/2 ≤ p.ε
    by_contra! hc
    have pos : 0 < l := by linarith
    have h := stationary 0 (by simp [alphabet])
    simp only [target,depth,write] at h
    apply (not_lt_of_ge (h.trans (min_le_left _ _)))
    apply lt_min <;> linarith [mul_pos p.rate pos,mul_nonneg slope (show 0 ≤ u by linarith)]
  · change 1-p.ε ≤ (l+u)/2
    by_contra! hc
    have pos : 0 < 1-u := by linarith
    have h := stationary 1 (by simp [alphabet])
    simp only [target,depth,write] at h
    apply (not_lt_of_ge (h.trans (min_le_right _ _)))
    apply lt_min <;> linarith [mul_pos p.rate pos,mul_nonneg slope (show 0 ≤ 1-l by linarith)]
  · change |(l+u)/2-p.mid i| ≤ p.η*p.ε
    rw [abs_le]
    constructor
    · by_contra! hc
      have h := stationary _ (p.test_mem i true)
      simp only [target,depth,write,test,↓reduceIte] at h
      have hv : 0 < p.mid i + (1-p.η)*p.ε - u := by linarith
      have hδ : 0 < p.mid i - (l+u)/2 - p.η*p.ε := by linarith
      apply (not_lt_of_ge (h.trans (min_le_right _ _)))
      apply lt_min <;> linarith [mul_pos p.rate hv,mul_nonneg slope hδ.le]
    · by_contra! hc
      have h := stationary _ (p.test_mem i false)
      simp only [target,depth,write,test,Bool.false_eq_true,↓reduceIte] at h
      have hv : 0 < l - (p.mid i - (1-p.η)*p.ε) := by linarith
      have hδ : 0 < (l+u)/2 - p.mid i - p.η*p.ε := by linarith
      apply (not_lt_of_ge (h.trans (min_le_left _ _)))
      apply lt_min <;> linarith [mul_pos p.rate hv,mul_nonneg slope hδ.le]

end Cell
end
end SSM.Async

#print axioms SSM.Async.Cell.forced
#print axioms SSM.Async.Cell.unique
#print axioms SSM.Async.Cell.card_alphabet
