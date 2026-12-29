import OrderedWorkloadRunsCount

/-! Semantics of the backward dynamic program for reduced subsequences.
A row forbids the immediately preceding letter. -/
namespace SSM.OrderedWorkload.Runs
open List
variable {A : Type} [DecidableEq A]

def pool (s : List A) (k : ℕ) :=
  s.sublists.toFinset.filter (fun w => w.length = k ∧ w.Chain' (· ≠ ·))

def row (a : A) (s : List A) (k : ℕ) :=
  (pool s k).filter (fun w => w.head? ≠ some a)

/-- Suffix strictly after the earliest occurrence of a. -/
def next (a : A) : List A → Option (List A)
  | [] => none
  | b::s => if a = b then some s else next a s

def shadow (a : A) (s : List A) (k : ℕ) :=
  match next a s with
  | none => ∅
  | some z => row a z k

theorem mem_pool (s w : List A) (k : ℕ) :
    w ∈ pool s k ↔ w <+ s ∧ w.length = k ∧ w.Chain' (· ≠ ·) := by
  simp only [pool,Finset.mem_filter,List.mem_toFinset,List.mem_sublists]

theorem pool_zero (s : List A) : pool s 0 = {[]} := by
  ext w
  cases w <;> simp [mem_pool]

theorem row_zero (a : A) (s : List A) : row a s 0 = {[]} := by
  ext w
  cases w <;> simp [row,pool_zero]

theorem pool_nil (k : ℕ) : pool ([] : List A) (k+1) = ∅ := by
  ext w
  cases w <;> simp [mem_pool]

theorem pool_D (s : List A) (k : ℕ) : (pool s (k+1)).card = D s (k+1) := by
  unfold D
  congr 1
  ext w
  rw [Finset.mem_filter,mem_shapes,mem_pool]
  constructor
  · rintro ⟨hs,h,hc⟩
    exact ⟨⟨hs,fun e => by simp [e] at h,hc⟩,h⟩
  · exact fun h => ⟨h.1.1,h.2,h.1.2.2⟩

theorem start_here (a : A) (s u : List A) (k : ℕ) :
    a::u ∈ pool (a::s) (k+1) ↔ u ∈ row a s k := by
  rw [mem_pool,cons_sublist_cons,row,Finset.mem_filter,mem_pool]
  cases u <;> simp [List.chain'_cons,and_assoc,and_comm,and_left_comm,ne_comm,eq_comm]

theorem start_later (a : A) (s u : List A) (k : ℕ) :
    a::u ∈ pool s (k+1) ↔ u ∈ shadow a s k := by
  induction s with
  | nil => simp [pool_nil,shadow,next]
  | cons b s ih =>
    by_cases e : a = b
    · subst b
      rw [start_here]
      simp [shadow,next]
    · have eq : shadow a (b::s) k = shadow a s k := by simp [shadow,next,e]
      rw [eq,← ih,mem_pool,mem_pool,List.sublist_cons_iff]
      simp [e]

theorem row_cons (a : A) (s : List A) (k : ℕ) : row a (a::s) k = row a s k := by
  ext w
  simp only [row,Finset.mem_filter,mem_pool,List.sublist_cons_iff]
  apply and_congr_left
  intro h
  have no : ¬ ∃ z, w = a::z ∧ z <+ s := by
    rintro ⟨z,rfl,_⟩
    exact h rfl
  simp [no]

theorem split_card (a : A) (s : List A) (k : ℕ) (T : Finset (List A))
    (ok : ∀ u, a::u ∈ pool s (k+1) ↔ u ∈ T) :
    (pool s (k+1)).card = (row a s (k+1)).card + T.card := by
  have eq : pool s (k+1) = row a s (k+1) ∪ T.image (List.cons a) := by
    ext w
    rw [Finset.mem_union,row,Finset.mem_filter,Finset.mem_image]
    constructor
    · intro hw
      by_cases h : w.head? = some a
      · right
        cases w with
        | nil => contradiction
        | cons b u =>
          have e : b = a := Option.some.inj h
          subst b
          exact ⟨u,(ok u).mp hw,rfl⟩
      · exact Or.inl ⟨hw,h⟩
    · rintro (h|⟨u,h,rfl⟩)
      · exact h.1
      · exact (ok u).mpr h
  rw [eq,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ List.cons_injective]
  rw [Finset.disjoint_left]
  intro w hw h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_filter.mp hw).2 rfl

/-- Reverse sweep. Subtract the continuation after the next matching letter.
The additive identity also proves there is no natural-number underflow. -/
theorem after_step (a : A) (s : List A) (k : ℕ) :
    (pool s (k+1)).card = (row a s (k+1)).card + (shadow a s k).card :=
  split_card a s k _ (fun u => start_later a s u k)

theorem after_sub (a : A) (s : List A) (k : ℕ) :
    (row a s (k+1)).card = (pool s (k+1)).card - (shadow a s k).card := by
  rw [after_step,Nat.add_sub_cancel]

theorem total_step (a : A) (s : List A) (k : ℕ) :
    (pool (a::s) (k+1)).card = (row a s (k+1)).card + (row a s k).card := by
  rw [split_card a (a::s) k _ (fun u => start_here a s u k),row_cons]

theorem pool_cons (a : A) (s : List A) (k : ℕ) :
    pool (a::s) (k+1) = row a s (k+1) ∪ (row a s k).image (List.cons a) := by
  ext w
  rw [← row_cons a s (k+1),row,Finset.mem_union,Finset.mem_filter,Finset.mem_image]
  cases w with
  | nil => simp [mem_pool]
  | cons b u =>
    by_cases e : b = a
    · subst b
      simp [start_here]
    · simp [e,Ne.symm e]

theorem pool_compress (s : List A) (k : ℕ) : pool (compress s) k = pool s k := by
  induction s generalizing k with
  | nil => rfl
  | cons a s ih =>
    cases k with
    | zero => rw [pool_zero,pool_zero]
    | succ k =>
      rw [compress]
      split
      · rename_i h
        rw [ih]
        cases s with
        | nil => contradiction
        | cons b s =>
          have e : b = a := Option.some.inj h
          subst b
          rw [pool_cons a (a::s),row_cons,row_cons,pool_cons]
      · rw [pool_cons,pool_cons a s]
        simp only [row,ih]

end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.after_sub
#print axioms SSM.OrderedWorkload.Runs.total_step
#print axioms SSM.OrderedWorkload.Runs.pool_compress
