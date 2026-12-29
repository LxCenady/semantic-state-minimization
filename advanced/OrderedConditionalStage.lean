import OrderedConditionalGroups

/-! One stage handles a positive run of the old answer. The cut rank is the
high digit and the code of the remaining stages is the low digit. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (a : A) (W : Pattern A B → ℕ) (s : Pattern A B) (n : ℕ)

def encodeStage (v : List B) (t : Pattern A B) (l : ℕ) :=
  let u := compress v
  let k := u.length - 1
  start a W s n k + emit a (weight W n k) s ∅ (k+1) u (subsetRank (ends 0 v) * W t + l)

def decodeStage (r : ℕ) : List B × Pattern A B × ℕ :=
  let k := groupOf a W s n r
  let p := parse a (weight W n k) s ∅ (k+1) (r - start a W s n k)
  match p.1 with
  | [] => ([],[],0)
  | b::u =>
    let t := p.2.1
    let l := p.2.2
    (Expansion.decode n b u (l / W t),t,l % W t)

theorem digit (d w j l : ℕ) (h : j < d) (hl : l < w) :
    j*w + l < d*w ∧ (j*w + l)/w = j ∧ (j*w + l)%w = l := by
  have hi : j*w + l < (j+1)*w := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hl _
  refine ⟨hi.trans_le (Nat.mul_le_mul_right _ h),
    Nat.div_eq_of_lt_le (Nat.le_add_right _ _) hi,?_⟩
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl]

variable [Fintype B]

theorem encode_stage_ok (v : List B) (t : Pattern A B) (l : ℕ)
    (len : v.length = n+1) (h : follow s ((compress v).map (Prod.mk a)) = some t)
    (hl : l < W t) :
    encodeStage a W s n v t l < total a W s n ∧
      decodeStage a W s n (encodeStage a W s n v t l) = (v,t,l) := by
  cases shape : compress v with
  | nil =>
    rw [(compress_nil v).mp shape] at len
    simp at len
  | cons b u =>
    let e : Expansion n b u := ⟨v,(mem_fiber _ _ _).mpr ⟨len,shape⟩⟩
    have red := compressed v
    rw [shape] at red h
    have path : Path a s ∅ (u.length+1) (b::u) t := ⟨rfl,red,by simp,h⟩
    have rankeq : subsetRank (ends 0 v) = (Expansion.rank e).val := subsetRank_ends e
    obtain ⟨fit,div,mod⟩ := digit _ _ _ _ (Expansion.rank e).isLt hl
    obtain ⟨lo,inv⟩ := emit_ok a (weight W n u.length) s ∅ _ _ _ _ path fit
    obtain ⟨bound,find⟩ := join a W s n _ _ lo
    simp only [encodeStage,shape,length_cons,Nat.add_sub_cancel,rankeq]
    refine ⟨bound,?_⟩
    simp only [decodeStage,find,Nat.add_sub_cancel_left,inv,div,mod,Expansion.decode_rank]
    rfl

theorem decode_stage_ok (r : ℕ) (hr : r < total a W s n) :
    ∃ v t l, decodeStage a W s n r = (v,t,l) ∧ v.length = n+1 ∧
      follow s ((compress v).map (Prod.mk a)) = some t ∧
      l < W t ∧ encodeStage a W s n v t l = r := by
  let k := groupOf a W s n r
  obtain ⟨lo,hi⟩ := separate a W s n r hr
  obtain ⟨w,t,d,eq,path,hd,he⟩ := parse_ok a (weight W n k) s ∅ _ _ hi
  cases w with
  | nil => simp [Path] at path
  | cons b u =>
    have len : u.length = k := Nat.succ.inj path.1
    change d < n.choose k * W t at hd
    have wt : 0 < W t := Nat.pos_of_ne_zero fun e => by simp [e] at hd
    have cut : d / W t < n.choose u.length := by
      rw [len]
      exact (Nat.div_lt_iff_lt_mul wt).mpr hd
    obtain ⟨e,h⟩ := (Expansion.bijective n b u path.2.1).2 ⟨_,cut⟩
    have rankeq : (Expansion.rank e).val = d / W t := congrArg Fin.val h
    have dec : Expansion.decode n b u (d / W t) = e.val := by
      rw [← rankeq,Expansion.decode_rank]
    unfold k at len he eq
    refine ⟨e.val,t,d % W t,?_,Expansion.size e,?_,Nat.mod_lt _ wt,?_⟩
    · simp only [decodeStage,eq,dec]
    · rw [Expansion.shape e]
      exact path.2.2.2
    · simp only [encodeStage,Expansion.shape e,length_cons,Nat.add_sub_cancel,
        subsetRank_ends e,rankeq,Nat.div_add_mod',len,he]
      exact Nat.add_sub_of_le lo

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.encode_stage_ok
#print axioms SSM.OrderedWorkload.Conditional.decode_stage_ok
