import E84Intervals
open Finset
namespace E84.Plan

variable {P : Finset ℕ} {c price : ℕ → ℕ → ℕ} {B m a y n : ℕ}

/-- P contains the permitted boundary ranks, which can be nonuniform. -/
def pool (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a : ℕ) :=
  insert a (P.filter fun y => a<y ∧ c a y ≤ B)

def jump (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a : ℕ) :=
  (pool P c B a).max' ⟨a,mem_insert_self ..⟩

lemma jump_mem (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a : ℕ) :
    jump P c B a ∈ pool P c B a := max'_mem _ _

lemma to_jump {x : ℕ} (h : x ∈ pool P c B a) : x ≤ jump P c B a :=
  le_max' _ _ h

lemma stays (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a : ℕ) : a ≤ jump P c B a :=
  to_jump (mem_insert_self ..)

def greedy (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => jump P c B (greedy P c B a k)

/-- Stopping early is allowed. A stationary step does not consume a segment. -/
inductive Walk (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a : ℕ) : ℕ → ℕ → Prop
  | start : Walk P c B a 0 a
  | step {k x y} (w : Walk P c B a k x) (h : y ∈ pool P c B x) : Walk P c B a (k+1) y

theorem dominates (hc : Shrinks c) (h : Walk P c B a m y) : y ≤ greedy P c B a m := by
  induction h with
  | start => exact le_rfl
  | @step k x y w hy ih =>
    rw [greedy]
    by_cases hh : y ≤ greedy P c B a k
    · exact hh.trans (stays ..)
    have hx := lt_of_not_ge hh
    rcases mem_insert.mp hy with rfl | he
    · exact ih.trans (stays ..)
    obtain ⟨hP,_,hB⟩ := mem_filter.mp he
    exact to_jump (mem_insert_of_mem (mem_filter.mpr ⟨hP,hx,(hc ih hx.le le_rfl).trans hB⟩))

lemma greedy_walk (P : Finset ℕ) (c : ℕ → ℕ → ℕ) (B a m : ℕ) :
    Walk P c B a m (greedy P c B a m) := by
  induction m with
  | zero => exact .start
  | succ k ih => exact .step ih (jump_mem ..)

lemma walk_le (ha : a≤n) (hn : ∀ x ∈ P,x≤n) (h : Walk P c B a m y) : y ≤ n := by
  induction h with
  | start => exact ha
  | step _ hy ih =>
    rcases mem_insert.mp hy with rfl|h
    · exact ih
    exact hn _ (mem_filter.mp h).1

theorem greedy_iff (hc : Shrinks c) (ha : a≤n) (hn : ∀ x ∈ P,x≤n) :
    Walk P c B a m n ↔ greedy P c B a m=n := by
  refine ⟨fun h => le_antisymm (walk_le ha hn (greedy_walk ..)) (dominates hc h),?_⟩
  intro h
  exact h ▸ greedy_walk P c B a m

lemma relax {b : ℕ} (h : Walk P c b a m y) (hb : b≤B) : Walk P c B a m y := by
  induction h with
  | start => exact .start
  | step _ hy ih =>
    refine .step ih ?_
    rcases mem_insert.mp hy with rfl|he
    · exact mem_insert_self ..
    obtain ⟨hp,hx,hc⟩ := mem_filter.mp he
    exact mem_insert_of_mem (mem_filter.mpr ⟨hp,hx,hc.trans hb⟩)

/-- A success and the failure at one bit less certify the true minimum. -/
theorem optimal_segments (hc : Shrinks c) (ha : a≤n) (hn : ∀ x ∈ P,x≤n)
    (h : greedy P c B a m=n) (h' : 0<B → greedy P c (B-1) a m≠n) :
    ∀ b, Walk P c b a m n ↔ B≤b := by
  intro b
  constructor
  · intro hb
    by_contra! hh
    exact h' (by omega) ((greedy_iff hc ha hn).mp (relax hb (by omega)))
  exact relax ((greedy_iff hc ha hn).mpr h)

/-- A path pays the declared reservation on every traversed edge.
Free final residuals and metadata are part of the chosen price function. -/
inductive Paid (P : Finset ℕ) (c price : ℕ → ℕ → ℕ) (B : ℕ) : ℕ → ℕ → Prop
  | zero (h : 0∈P) : Paid P c price B 0 0
  | add {i j v} (p : Paid P c price B i v) (hj : j∈P)
      (hlt : i<j) (hc : c i j≤B) : Paid P c price B j (v+price i j)

structure Dist (P : Finset ℕ) (c price : ℕ → ℕ → ℕ) (B : ℕ) (D : ℕ → ℕ) : Prop where
  start : D 0=0
  zero : 0 ∈ P
  triangle : ∀ i ∈ P, ∀ j ∈ P, i<j → c i j≤B → D j≤D i+price i j
  back : ∀ j ∈ P, 0<j → ∃ i ∈ P, i<j ∧ c i j≤B ∧ D j=D i+price i j

variable {D : ℕ → ℕ}

lemma dist_le (h : Dist P c price B D) {v : ℕ} (hp : Paid P c price B n v) :
    n ∈ P ∧ D n ≤ v := by
  induction hp with
  | zero h0 => exact ⟨h0,h.start.le⟩
  | add p hj hlt hc ih =>
    exact ⟨hj,(h.triangle _ ih.1 _ hj hlt hc).trans (Nat.add_le_add_right ih.2 _)⟩

lemma dist_paid (h : Dist P c price B D) (hn : n ∈ P) : Paid P c price B n (D n) := by
  induction n using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j=0
    · rw [hj,h.start]; exact .zero h.zero
    obtain ⟨i,hi,hlt,hc,he⟩ := h.back j hn (by omega)
    rw [he]
    exact .add (ih i hlt hi) hn hlt hc

theorem reservation_iff (h : Dist P c price B D) (hn : n ∈ P) (b : ℕ) :
    (∃ v ≤ b,Paid P c price B n v) ↔ D n≤b := by
  constructor
  · rintro ⟨v,hv,hp⟩
    exact (dist_le h hp).2.trans hv
  exact fun hh => ⟨_,hh,dist_paid h hn⟩

def reserve (n a b : ℕ) : ℕ :=
  if b=n then 0 else 8+(bits ((n-a).choose (b-a))+2+7)/8
end E84.Plan
