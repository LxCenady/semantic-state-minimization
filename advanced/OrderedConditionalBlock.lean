import OrderedConditionalPath

/-! Weighted branch offsets. The final residue may be any number strictly
below the weight of the suffix, including a packed cut and future rank. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (a : A) (W : Pattern A B → ℕ)

def emit : Pattern A B → Finset B → ℕ → List B → ℕ → ℕ
  | _, _, 0, _, r => r
  | [], _, _+1, _, _ => 0
  | (c,b)::s, ban, k+1, u, r =>
    if c = a ∧ b ∉ ban then
      if u.head? = some b then emit s {b} k u.tail r
      else mass a W s {b} k + emit s (insert b ban) (k+1) u r
    else emit s ban (k+1) u r

def parse : Pattern A B → Finset B → ℕ → ℕ → List B × Pattern A B × ℕ
  | s, _, 0, r => ([],s,r)
  | [], _, _+1, _ => ([],[],0)
  | (c,b)::s, ban, k+1, r =>
    if c = a ∧ b ∉ ban then
      if r < mass a W s {b} k then
        let p := parse s {b} k r
        (b::p.1,p.2)
      else parse s (insert b ban) (k+1) (r - mass a W s {b} k)
    else parse s ban (k+1) r

theorem emit_ok (s : Pattern A B) (ban : Finset B) (k : ℕ) (u : List B) (t : Pattern A B)
    (r : ℕ) (p : Path a s ban k u t) (h : r < W t) :
    emit a W s ban k u r < mass a W s ban k ∧
    parse a W s ban k (emit a W s ban k u r) = (u,t,r) := by
  induction s generalizing ban k u with
  | nil =>
    cases k with
    | zero =>
      obtain ⟨rfl,rfl⟩ := (path_zero _ _ _ _ _).mp p
      exact ⟨h,rfl⟩
    | succ k => exact (path_none _ _ _ _ _ p).elim
  | cons q s ih =>
    obtain ⟨c,b⟩ := q
    cases k with
    | zero =>
      obtain ⟨rfl,rfl⟩ := (path_zero _ _ _ _ _).mp p
      exact ⟨h,rfl⟩
    | succ k =>
      rw [emit,mass,parse]
      by_cases e : c = a ∧ b ∉ ban
      · obtain ⟨rfl,hb⟩ := e
        simp only [hb,not_false_eq_true,and_self,if_true]
        by_cases hu : u.head? = some b
        · obtain ⟨v,rfl⟩ := head?_eq_some_iff.mp hu
          obtain ⟨lo,he⟩ := ih _ _ _ ((path_first _ _ _ _ _ _ _ hb).mp p)
          rw [if_pos hu,tail_cons,if_pos lo,he]
          exact ⟨lo.trans_le (Nat.le_add_right _ _),rfl⟩
        · obtain ⟨lo,he⟩ := ih _ _ _ ((path_later _ _ _ _ _ _ _ hu).mp p)
          rw [if_neg hu,if_neg (not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
          exact ⟨Nat.add_lt_add_left lo _,he⟩
      · simp only [if_neg e]
        exact ih _ _ _ ((path_skip _ _ _ _ _ _ _ _ e).mp p)

theorem parse_ok (s : Pattern A B) (ban : Finset B) (k r : ℕ)
    (h : r < mass a W s ban k) :
    ∃ u t l, parse a W s ban k r = (u,t,l) ∧ Path a s ban k u t ∧
      l < W t ∧ emit a W s ban k u l = r := by
  induction s generalizing ban k r with
  | nil =>
    cases k with
    | zero => exact ⟨[],[],r,rfl,(path_zero _ _ _ _ _).mpr ⟨rfl,rfl⟩,h,rfl⟩
    | succ k => rw [mass] at h; omega
  | cons q s ih =>
    obtain ⟨c,b⟩ := q
    cases k with
    | zero => exact ⟨[],_,r,rfl,(path_zero _ _ _ _ _).mpr ⟨rfl,rfl⟩,h,rfl⟩
    | succ k =>
      rw [mass] at h
      rw [parse]
      by_cases e : c = a ∧ b ∉ ban
      · rw [if_pos e] at h ⊢
        obtain ⟨rfl,hb⟩ := e
        by_cases lo : r < mass c W s {b} k
        · obtain ⟨u,t,l,he,hp,hl,hr⟩ := ih _ _ _ lo
          rw [if_pos lo,he]
          refine ⟨b::u,t,l,rfl,(path_first _ _ _ _ _ _ _ hb).mpr hp,hl,?_⟩
          rw [emit,if_pos ⟨rfl,hb⟩,head?_cons,if_pos rfl,tail_cons,hr]
        · have hi : r - mass c W s {b} k < mass c W s (insert b ban) (k+1) := by omega
          obtain ⟨u,t,l,he,hp,hl,hr⟩ := ih _ _ _ hi
          have no := hp.2.2.1 b (Finset.mem_insert_self _ _)
          rw [if_neg lo]
          refine ⟨u,t,l,he,(path_later _ _ _ _ _ _ _ no).mpr hp,hl,?_⟩
          rw [emit,if_pos ⟨rfl,hb⟩,if_neg no,hr,Nat.add_sub_of_le (not_lt.mp lo)]
      · rw [if_neg e] at h ⊢
        obtain ⟨u,t,l,he,hp,hl,hr⟩ := ih _ _ _ h
        refine ⟨u,t,l,he,(path_skip _ _ _ _ _ _ _ _ e).mpr hp,hl,?_⟩
        rw [emit,if_neg e,hr]

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.emit_ok
#print axioms SSM.OrderedWorkload.Conditional.parse_ok
