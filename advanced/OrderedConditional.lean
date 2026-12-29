import OrderedWorkloadRunsRank

/-! Conditional answers for an arbitrary joint pattern. At each change of the
old answer the joint word must advance to a strictly later pattern cell. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Return the suffix strictly after a leftmost embedding. -/
def follow (s : List C) : List C → Option (List C)
  | [] => some s
  | c::w => (Runs.next c s).bind fun t => follow t w

theorem next_iff (s : List C) (c : C) (w : List C) :
    c::w <+ s ↔ ∃ t, Runs.next c s = some t ∧ w <+ t := by
  induction s with
  | nil => simp [Runs.next]
  | cons d s ih =>
    by_cases h : c = d
    · subst d
      simp [Runs.next]
    · rw [sublist_cons_iff,ih]
      simp [Runs.next,h]

theorem follow_iff (s u w : List C) :
    u ++ w <+ s ↔ ∃ t, follow s u = some t ∧ w <+ t := by
  induction u generalizing s with
  | nil => simp [follow]
  | cons c u ih =>
    rw [cons_append,next_iff]
    cases h : Runs.next c s with
    | none => simp [follow,h]
    | some t => simp [follow,h,ih]

/-- Each run (a,n) covers n+1 rows. -/
def old : List (A × ℕ) → List A
  | [] => []
  | (a,n)::ds => replicate (n+1) a ++ old ds

def Good : List (A × ℕ) → Prop
  | [] => True
  | (a,_)::ds => (old ds).head? ≠ some a ∧ Good ds

def push (a : A) : List (A × ℕ) → List (A × ℕ)
  | [] => [(a,0)]
  | (b,n)::ds => if a = b then (a,n+1)::ds else (a,0)::(b,n)::ds

def plan : List A → List (A × ℕ)
  | [] => []
  | a::x => push a (plan x)

theorem plan_ok (x : List A) : old (plan x) = x ∧ Good (plan x) := by
  induction x with
  | nil => exact ⟨rfl,trivial⟩
  | cons a x ih =>
    rw [plan]
    cases h : plan x with
    | nil =>
      rw [h] at ih
      rw [← ih.1]
      simp [push,old,Good]
    | cons p ds =>
      obtain ⟨b,n⟩ := p
      rw [h] at ih
      rw [← ih.1]
      by_cases e : a = b
      · subst b
        rw [push,if_pos rfl]
        exact ⟨by simp [old,replicate_succ],ih.2⟩
      · refine ⟨by simp [push,e,old],?_⟩
        rw [push,if_neg e,Good]
        exact ⟨by simp [old,replicate_succ,Ne.symm e],ih.2⟩

abbrev Pattern (A B : Type) := List (A × B)

def Compat (s : Pattern A B) (x : List A) (y : List B) : Prop :=
  y.length = x.length ∧ compress (zip x y) <+ s

omit [DecidableEq A] [DecidableEq B] in
theorem zip_const (a : A) (v : List B) :
    zip (replicate v.length a) v = v.map (Prod.mk a) := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [length_cons,replicate_succ,zip_cons_cons,ih,map_cons]

theorem compress_block (a : A) (v : List B) (xs : List A) (ys : List B)
    (diff : xs.head? ≠ some a) :
    compress (v.map (Prod.mk a) ++ zip xs ys) =
      (compress v).map (Prod.mk a) ++ compress (zip xs ys) := by
  induction v with
  | nil => simp [compress]
  | cons b v ih =>
    have h : ((v.map (Prod.mk a) ++ zip xs ys).head? = some (a,b)) ↔ v.head? = some b := by
      cases v with
      | cons d v => simp
      | nil => cases xs <;> cases ys <;> simp_all only [head?_cons,Option.some.injEq,
          zip_cons_cons,map_nil,nil_append,head?_nil,reduceCtorEq,Prod.mk.injEq,
          zip_nil_left,zip_nil_right,false_and,ne_eq]
    simp only [map_cons,cons_append,compress,h,ih]
    split <;> simp

theorem compat_split (s : Pattern A B) (a : A) (v z : List B) (x : List A)
    (diff : x.head? ≠ some a) :
    Compat s (replicate v.length a ++ x) (v ++ z) ↔
      ∃ t, follow s ((compress v).map (Prod.mk a)) = some t ∧ Compat t x z := by
  simp only [Compat,length_append,length_replicate,Nat.add_right_inj]
  rw [zip_append length_replicate,zip_const,compress_block a v x z diff,follow_iff]
  exact ⟨fun ⟨e,t,h,ht⟩ => ⟨t,h,e,ht⟩,fun ⟨t,h,e,ht⟩ => ⟨e,t,h,ht⟩⟩

theorem compat_cons (s : Pattern A B) (a : A) (n : ℕ) (ds : List (A × ℕ)) (y : List B)
    (hg : Good ((a,n)::ds)) :
    Compat s (old ((a,n)::ds)) y ↔ ∃ v z t, y = v ++ z ∧ v.length = n+1 ∧
      follow s ((compress v).map (Prod.mk a)) = some t ∧ Compat t (old ds) z := by
  rw [old]
  constructor
  · intro h
    have e := h.1
    rw [length_append,length_replicate] at e
    have len : (y.take (n+1)).length = n+1 := by rw [length_take]; omega
    have split := compat_split s a (y.take (n+1)) (y.drop (n+1)) (old ds) hg.1
    rw [len,take_append_drop] at split
    obtain ⟨t,ht,hc⟩ := split.mp h
    exact ⟨_,_,t,(take_append_drop _ _).symm,len,ht,hc⟩
  · rintro ⟨v,z,t,rfl,len,h,hc⟩
    rw [← len]
    exact (compat_split s a v z _ hg.1).mpr ⟨t,h,hc⟩

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.plan_ok
#print axioms SSM.OrderedWorkload.Conditional.compat_cons
