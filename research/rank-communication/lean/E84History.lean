import E84Letter
/-! Full histories, observed histories and exact accounting of finite prefix costs. -/
open Finset Real
noncomputable section
namespace E84

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
  {x : α} {i n : ℕ}

def pre (X : ℕ → α → β) (n : ℕ) (x : α) (j : Fin n) : β := X j.val x
def cell (s : Finset α) (X : ℕ → α → β) (i : ℕ) (x : α) :=
  s.filter (fun y => pre X i y = pre X i x)
def step (s : Finset α) (X : ℕ → α → β) (i : ℕ) (x : α) :=
  loss (cell s X i x) (X i) x

omit [DecidableEq β] in
lemma pre_iff {X : ℕ → α → β} {y : α} :
    pre X i x = pre X i y ↔ ∀ j < i, X j x = X j y :=
  ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h _ j.isLt⟩

omit [DecidableEq β] [DecidableEq γ] in
lemma pre_mono {X : ℕ → α → β} {Y : ℕ → α → γ} {y : α}
    (h : pre X i x = pre X i y)
    (hXY : ∀ j < i, X j x = X j y → Y j x = Y j y) : pre Y i x = pre Y i y :=
  pre_iff.mpr fun j hj => hXY j hj (pre_iff.mp h j hj)

lemma self_mem (hx : x ∈ s) (X : ℕ → α → β) (i : ℕ) : x ∈ cell s X i x :=
  mem_filter.mpr ⟨hx,rfl⟩

lemma cell_succ (s : Finset α) (X : ℕ → α → β) (i : ℕ) (x : α) :
    cell s X (i+1) x = (cell s X i x).filter fun y => X i y = X i x := by
  ext y
  simp only [cell,mem_filter,pre_iff]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨⟨hy,fun j hj => h j (by omega)⟩,h i (by omega)⟩
  · rintro ⟨⟨hy,h⟩,hi⟩
    refine ⟨hy,fun j hj => ?_⟩
    by_cases he : j=i
    · exact he.symm ▸ hi
    exact h j (by omega)

lemma step_eq (hx : x ∈ s) (X : ℕ → α → β) (i : ℕ) :
    step s X i x = log (cell s X i x).card - log (cell s X (i+1) x).card := by
  simp only [step,loss,prob,← cell_succ]
  rw [log_div (rpos ⟨x,self_mem hx X (i+1)⟩).ne' (rpos ⟨x,self_mem hx X i⟩).ne',neg_sub]

lemma steps_eq (hx : x ∈ s) (X : ℕ → α → β) (n : ℕ) :
    ∑ i ∈ range n, step s X i x = loss s (pre X n) x := by
  have h0 : cell s X 0 x = s := by simp [cell,pre_iff]
  simp only [step_eq hx]
  rw [sum_range_sub' (fun i => log (cell s X i x).card),h0]
  change _ = -log (((cell s X n x).card:ℝ)/s.card)
  rw [log_div (rpos ⟨x,self_mem hx X n⟩).ne' (rpos ⟨x,hx⟩).ne', neg_sub]

lemma full_steps (X : ℕ → α → β)
    (hinj : Set.InjOn (pre X n) ↑s) :
    ∑ i ∈ range n, ∑ x ∈ s, step s X i x = (s.card:ℝ)*log s.card := by
  classical
  rw [sum_comm,show (s.card:ℝ)*log s.card = ∑ _x ∈ s, log s.card by simp]
  refine sum_congr rfl fun x hx => ?_
  have h : cell s X n x = {x} := by
    ext y
    simp only [cell,mem_filter,mem_singleton]
    exact ⟨fun he => hinj he.1 hx he.2, by rintro rfl; exact ⟨hx,rfl⟩⟩
  rw [steps_eq hx]
  change -log (((cell s X n x).card:ℝ)/s.card) = _
  simp [h]

lemma read_steps (hs : s.Nonempty) (X : ℕ → α → β) (n : ℕ) :
    ∑ i ∈ range n, ∑ x ∈ s, step s X i x / log 2 ≤
      (s.card:ℝ)*log (s.image (pre X n)).card / log 2 := by
  rw [sum_comm]
  simp only [← sum_div]
  refine div_le_div_of_nonneg_right ?_ ltwo.le
  rw [sum_congr rfl (fun x hx => steps_eq hx X n)]
  exact loss_cap hs _

def bin (X : ℕ → α → ℕ) (j i : ℕ) := cut (X i) j
lemma below (s : Finset α) (X : ℕ → α → ℕ) (i : ℕ) (x : α) (j : ℕ) :
    cell s X i x ⊆ cell s (bin X j) i x := by
  intro y hy
  obtain ⟨h,hp⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h,pre_mono hp (fun k _ he => by simp [bin,cut,he])⟩

lemma read_refine {X : ℕ → α → β} {Y : ℕ → α → γ} (hx : x ∈ s)
    (h : cell s X i x ⊆ cell s Y i x) :
    ∑ y ∈ cell s X i x, loss (cell s X i x) (Y i) y / log 2 ≤
      ∑ y ∈ cell s X i x, step s Y i y / log 2 := by
  rw [← sum_div,← sum_div]
  apply div_le_div_of_nonneg_right _ ltwo.le
  refine (loss_refine ⟨x,self_mem hx X i⟩ h (Y i)).trans (le_of_eq ?_)
  refine sum_congr rfl fun y hy => ?_
  have he : cell s Y i y = cell s Y i x := by
    unfold cell
    rw [(mem_filter.mp (h hy)).2]
  rw [step,he]

end E84
