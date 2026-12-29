import FiveRewards

/-! The five coordinates on arbitrary finite words. Overlaps are counted
by ending positions. The packing grammar allows any number of unused bits. -/
namespace SSM.FiveRewards
open List

def endsWith (u v : Word) := decide (u <:+ v)

theorem ends_push (u v : Word) (a b : Bool) :
    endsWith (u++[a]) (v++[b]) = (endsWith u v && decide (a = b)) := by
  rw [Bool.eq_iff_iff,endsWith,endsWith,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨z,h⟩
    rw [← List.append_assoc,← List.concat_eq_append,← List.concat_eq_append,
      List.concat_inj] at h
    exact ⟨⟨z,h.1⟩,h.2⟩
  · rintro ⟨⟨z,h⟩,rfl⟩
    exact ⟨z,by rw [← List.append_assoc,h]⟩

theorem last_iff (v : Word) : last (state v).1 = endsWith [true] v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a _ =>
    rw [state_push]
    change last (advance (state v).1 a) = endsWith ([]++[true]) (v++[a])
    rw [next_last,ends_push]
    simp [endsWith]

theorem ten_iff (v : Word) : ten (state v).1 = endsWith [true,false] v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a _ =>
    rw [state_push]
    change ten (advance (state v).1 a) = endsWith ([true]++[false]) (v++[a])
    rw [next_ten,ends_push,last_iff]
    cases a <;> rfl

/-- Length of the trailing run, independently of the state machine. -/
def trailing (v : Word) := (v.reverse.takeWhile id).length

theorem pending_iff (v : Word) :
    pending (state v).1 = decide (trailing v % 2 = 1) := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a ih =>
    rw [state_push]
    change pending (advance (state v).1 a) = _
    rw [next_pending,ih]
    cases a
    · simp [trailing]
    · rw [Bool.eq_iff_iff]
      simp [trailing]
      omega

theorem suffix_state (v : Word) :
    last (state v).1 = endsWith [true] v ∧
    ten (state v).1 = endsWith [true,false] v ∧
    ((state v).1 = Suffix.even ∨ (state v).1 = Suffix.odd ↔
      endsWith [true,true] v = true) ∧
    pending (state v).1 = decide (trailing v % 2 = 1) := by
  refine ⟨last_iff v,ten_iff v,?_,pending_iff v⟩
  induction v using List.reverseRecOn with
  | nil => decide
  | append_singleton v a _ =>
    rw [state_push,show [true,true] = [true] ++ [true] from rfl,ends_push,← last_iff]
    change advance (state v).1 a = _ ∨ advance (state v).1 a = _ ↔ _
    cases (state v).1 <;> cases a <;> decide

theorem parity (v : Word) : (state v).2 = decide (v.length % 2 = 1) := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a ih =>
    rw [state_push]
    change (!(state v).2) = _
    rw [ih,Bool.eq_iff_iff]
    simp
    omega

/-- Count endpoints of overlapping occurrences, including every prefix length. -/
def endpoints (f : Word → Bool) (v : Word) := (v.inits.filter f).length
def overlap (u v : Word) := endpoints (endsWith u) v
def evenOnes := endpoints (fun v => endsWith [true] v && decide (v.length % 2 = 0))

theorem endpoints_push (f : Word → Bool) (v : Word) (a : Bool) :
    endpoints f (v++[a]) = endpoints f v + (f (v++[a])).toNat := by
  simp only [endpoints,List.inits_append,List.filter_append,List.length_append]
  change _ + ([v++[a]].filter f).length = _
  cases h : f (v++[a]) <;> simp [h]

theorem short_rewards (v : Word) :
    total v 0 = v.count true ∧ total v 1 = overlap [true,true] v ∧
    total v 2 = overlap [true,false,true] v ∧ total v 4 = evenOnes v := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | append_singleton v a ih =>
    obtain ⟨h0,h1,h2,h4⟩ := ih
    simp only [total_push,h0,h1,h2,h4,List.count_append]
    unfold overlap evenOnes
    simp only [endpoints_push]
    rw [show [true,true] = [true] ++ [true] from rfl,
      show [true,false,true] = [true,false] ++ [true] from rfl,
      ends_push,ends_push,← last_iff,← ten_iff,← last_iff (v++[a]),
      state_push]
    have hp : decide ((v++[a]).length % 2 = 0) = (state v).2 := by
      rw [parity,Bool.eq_iff_iff]
      simp
      omega
    rw [hp]
    change _ ∧ _ ∧ _ ∧ _ = _ + (last (advance (state v).1 a) && (state v).2).toNat
    rw [next_last]
    cases a <;> simp [inc]

/-- Every symbol may be skipped. A chosen copy consumes the two adjacent
ones, and the rest of the packing lies strictly before them. -/
inductive Packing : Word → ℕ → Prop where
  | nil : Packing [] 0
  | skip {v n} (a : Bool) : Packing v n → Packing (v++[a]) n
  | pair {v n} : Packing v n → Packing (v++[true,true]) (n+1)

theorem pair_incr (v : Word) : total (v++[true,true]) 3 = total v 3 + 1 := by
  rw [show v++[true,true] = (v++[true])++[true] by simp,total_push,total_push,state_push]
  change total v 3 + (pending (state v).1).toNat +
    (pending (advance (state v).1 true)).toNat = _
  rw [next_pending]
  cases pending (state v).1 <;> simp

theorem packing_upper {v : Word} {n : ℕ} (h : Packing v n) : n ≤ total v 3 := by
  induction h with
  | nil => exact Nat.zero_le _
  | skip a h ih =>
    rw [total_push]
    exact ih.trans (Nat.le_add_right _ _)
  | pair h ih =>
    rw [pair_incr]
    exact Nat.succ_le_succ ih

theorem packing_attained (v : Word) :
    Packing v (total v 3) ∧ (pending (state v).1 = true →
      ∃ z, v = z++[true] ∧ Packing z (total v 3)) := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨.nil,fun h => by contradiction⟩
  | append_singleton v a ih =>
    rw [total_push,state_push]
    change _ ∧ (pending (advance (state v).1 a) = true → _)
    rw [next_pending]
    cases a with
    | false => exact ⟨.skip false ih.1,fun h => by contradiction⟩
    | true =>
      change Packing _ (total v 3 + (pending (state v).1).toNat) ∧
        (_ → ∃ z, _ ∧ Packing z (total v 3 + (pending (state v).1).toNat))
      cases h : pending (state v).1 with
      | false => exact ⟨.skip true ih.1,fun _ => ⟨v,rfl,ih.1⟩⟩
      | true =>
        obtain ⟨z,hz,hp⟩ := ih.2 h
        exact ⟨by simpa only [hz,List.append_assoc,List.singleton_append] using Packing.pair hp,
          fun e => by contradiction⟩

theorem packing_max (v : Word) : IsGreatest {n | Packing v n} (total v 3) :=
  ⟨(packing_attained v).1,fun _ h => packing_upper h⟩

theorem reward_meaning (v : Word) :
    total v 0 = v.count true ∧ total v 1 = overlap [true,true] v ∧
    total v 2 = overlap [true,false,true] v ∧
    IsGreatest {n | Packing v n} (total v 3) ∧ total v 4 = evenOnes v := by
  obtain ⟨h,i,j,k⟩ := short_rewards v
  exact ⟨h,i,j,packing_max v,k⟩

end SSM.FiveRewards
#print axioms SSM.FiveRewards.packing_max
#print axioms SSM.FiveRewards.reward_meaning
