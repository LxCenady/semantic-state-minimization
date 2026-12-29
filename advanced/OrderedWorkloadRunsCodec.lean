import OrderedWorkloadRunsDP

/-! Block ranking of reduced words, ordered by the earliest available
occurrence of each next letter. Only row sizes enter the recursion. -/
namespace SSM.OrderedWorkload.Runs
open List
variable {A : Type} [DecidableEq A]

def allowed (s : List A) (ban : Finset A) (k : ℕ) :=
  (pool s k).filter (fun w => ∀ a ∈ ban, w.head? ≠ some a)

theorem allowed_zero (s : List A) (ban : Finset A) : allowed s ban 0 = {[]} := by
  ext w
  cases w <;> simp [allowed,pool_zero]

theorem allowed_single (a : A) (s : List A) (k : ℕ) : allowed s {a} k = row a s k := by
  ext w
  simp [allowed,row]

theorem allowed_all (s : List A) (k : ℕ) : allowed s ∅ k = pool s k := by
  ext w
  simp [allowed]

theorem blocked (a : A) (s : List A) (ban : Finset A) (k : ℕ) (h : a ∈ ban) :
    allowed (a::s) ban k = allowed s ban k := by
  ext w
  rw [allowed,allowed,Finset.mem_filter,Finset.mem_filter]
  apply and_congr_left
  intro hb
  have no := hb a h
  have hr : w ∈ row a (a::s) k ↔ w ∈ row a s k := by rw [row_cons]
  rw [row,row,Finset.mem_filter,Finset.mem_filter] at hr
  exact ⟨fun h => (hr.mp ⟨h,no⟩).1,fun h => (hr.mpr ⟨h,no⟩).1⟩

theorem split_allowed (a : A) (s : List A) (ban : Finset A) (k : ℕ) (h : a ∉ ban) :
    allowed (a::s) ban (k+1) =
      (row a s k).image (List.cons a) ∪ allowed s (insert a ban) (k+1) := by
  ext w
  have hr : w ∈ row a s (k+1) ↔ w ∈ pool s (k+1) ∧ w.head? ≠ some a := Finset.mem_filter
  rw [Finset.mem_union,allowed,allowed,Finset.mem_filter,Finset.mem_filter,pool_cons,
    Finset.mem_union,hr]
  simp only [Finset.forall_mem_insert]
  constructor
  · rintro ⟨hh,hb⟩
    rcases hh with ⟨hs,ha⟩|ht
    · exact Or.inr ⟨hs,ha,hb⟩
    · exact Or.inl ht
  · rintro (ht|⟨hs,ha,hb⟩)
    · refine ⟨Or.inr ht,?_⟩
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      intro b hb e
      exact h ((Option.some.inj e : a = b).symm ▸ hb)
    · exact ⟨Or.inl ⟨hs,ha⟩,hb⟩

theorem split_size (a : A) (s : List A) (ban : Finset A) (k : ℕ) (h : a ∉ ban) :
    (allowed (a::s) ban (k+1)).card =
      (row a s k).card + (allowed s (insert a ban) (k+1)).card := by
  rw [split_allowed a s ban k h,Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ List.cons_injective]
  rw [Finset.disjoint_left]
  intro w hw hb
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hb).2 a (Finset.mem_insert_self _ _) rfl

/-- Banned letters are the previous symbol and the failed earlier candidates
for this step. A successful step resets the set to just the matched letter. -/
def blockRank : List A → Finset A → ℕ → List A → ℕ
  | [], _, _, _ => 0
  | _::_, _, 0, _ => 0
  | _::_, _, _+1, [] => 0
  | a::s, ban, k+1, b::w =>
    if a ∈ ban then blockRank s ban (k+1) (b::w)
    else if a = b then blockRank s {a} k w
    else (row a s k).card + blockRank s (insert a ban) (k+1) (b::w)

def blockUnrank : List A → Finset A → ℕ → ℕ → List A
  | [], _, _, _ => []
  | _::_, _, 0, _ => []
  | a::s, ban, k+1, r =>
    if a ∈ ban then blockUnrank s ban (k+1) r
    else if r < (row a s k).card then a :: blockUnrank s {a} k r
    else blockUnrank s (insert a ban) (k+1) (r - (row a s k).card)

theorem block_ok (s : List A) (ban : Finset A) (k : ℕ) (w : List A)
    (hw : w ∈ allowed s ban k) :
    blockRank s ban k w < (allowed s ban k).card ∧
      blockUnrank s ban k (blockRank s ban k w) = w := by
  induction s generalizing ban k w with
  | nil =>
    cases k with
    | zero =>
      rw [allowed_zero,Finset.mem_singleton] at hw
      subst w
      simp [allowed_zero,blockRank,blockUnrank]
    | succ k => simp [allowed,pool_nil] at hw
  | cons a s ih =>
    cases k with
    | zero =>
      rw [allowed_zero,Finset.mem_singleton] at hw
      subst w
      simp [allowed_zero,blockRank,blockUnrank]
    | succ k =>
      cases w with
      | nil => simp [allowed,mem_pool] at hw
      | cons b w =>
        rw [blockRank,blockUnrank]
        by_cases hb : a ∈ ban
        · rw [blocked a s ban _ hb] at hw ⊢
          simpa only [if_pos hb] using ih _ _ _ hw
        · simp only [if_neg hb]
          rw [split_size _ _ _ _ hb]
          rw [split_allowed _ _ _ _ hb,Finset.mem_union] at hw
          rcases hw with ht|hs
          · obtain ⟨u,hu,e⟩ := Finset.mem_image.mp ht
            obtain ⟨rfl,rfl⟩ := List.cons.inj e
            rw [← allowed_single] at hu
            obtain ⟨bound,inv⟩ := ih _ _ _ hu
            rw [allowed_single] at bound
            simp only [ite_true,if_pos bound,inv,and_true]
            omega
          · have ne : a ≠ b := by
              intro eq
              subst b
              exact (Finset.mem_filter.mp hs).2 a (Finset.mem_insert_self _ _) rfl
            obtain ⟨bound,inv⟩ := ih _ _ _ hs
            rw [if_neg ne,if_neg (by omega),Nat.add_sub_cancel_left,inv]
            exact ⟨Nat.add_lt_add_left bound _,rfl⟩

abbrev Candidate (s : List A) (ban : Finset A) (k : ℕ) := ↥(allowed s ban k)

def ordinal (s : List A) (ban : Finset A) (k : ℕ) (w : Candidate s ban k) :
    Fin (allowed s ban k).card := ⟨_,(block_ok s ban k w.val w.property).1⟩

theorem ordinal_bijective (s : List A) (ban : Finset A) (k : ℕ) :
    Function.Bijective (ordinal s ban k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have eq : blockRank s ban k x.val = blockRank s ban k y.val := congrArg Fin.val h
    exact Subtype.ext ((block_ok s ban k x.val x.property).2.symm.trans
      ((congrArg (blockUnrank s ban k) eq).trans (block_ok s ban k y.val y.property).2))
  · unfold Candidate
    rw [Fintype.card_coe,Fintype.card_fin]

def blockCodec (s : List A) (ban : Finset A) (k : ℕ) :
    Candidate s ban k ≃ Fin (allowed s ban k).card where
  toFun := ordinal s ban k
  invFun r := ⟨blockUnrank s ban k r.val,by
    obtain ⟨x,rfl⟩ := (ordinal_bijective s ban k).2 r
    change blockUnrank s ban k (blockRank s ban k x.val) ∈ _
    rw [(block_ok s ban k x.val x.property).2]
    exact x.property⟩
  left_inv w := Subtype.ext (block_ok s ban k w.val w.property).2
  right_inv r := by
    obtain ⟨x,rfl⟩ := (ordinal_bijective s ban k).2 r
    exact congrArg (ordinal s ban k) (Subtype.ext (block_ok s ban k x.val x.property).2)

end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.block_ok
#print axioms SSM.OrderedWorkload.Runs.blockCodec
