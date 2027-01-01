import E84Refine
open Finset
namespace E84.Plan

def need (a b t : ℕ) := bits ((b-a).choose (t-a))
def cost (T : Finset ℕ) (raw : Bool) (a b : ℕ) :=
  T.sup fun t => if a<t ∧ t<b then (if raw then b-a else need a b t) else 0

lemma expand {a b x y t : ℕ} (ha : a≤x) (hx : x≤t) (hy : t≤y) (hb : y≤b) :
    need x y t ≤ need a b t := by
  apply bits_mono
  have ht : (y-x).choose (t-x) ≤ ((y-x)+(x-a)).choose ((t-x)+(x-a)) := by
    simpa using choose_separate (y-x) (x-a) (t-x) (x-a)
  rw [show y-x+(x-a)=y-a by omega,show t-x+(x-a)=t-a by omega] at ht
  exact ht.trans (Nat.choose_le_choose _ (by omega))

def Shrinks (c : ℕ → ℕ → ℕ) :=
  ∀ {a b x y : ℕ}, a≤x → x≤y → y≤b → c x y ≤ c a b

theorem cost_mono (T : Finset ℕ) (raw : Bool) : Shrinks (cost T raw) := by
  intro a b x y ha _ hb
  refine Finset.sup_le fun t ht => ?_
  refine le_trans ?_ (le_sup (s:=T)
    (f:=fun t => if a<t ∧ t<b then (if raw then b-a else need a b t) else 0) ht)
  by_cases h : x<t ∧ t<y
  · simp only [if_pos h,if_pos (show a<t ∧ t<b by omega)]
    cases raw
    · exact expand ha h.1.le h.2.le hb
    · simp only [if_true];omega
  rw [if_neg h]
  exact Nat.zero_le _

lemma cost_zero (T : Finset ℕ) (raw : Bool) {a b : ℕ}
    (h : ∀ t ∈ T, ¬(a<t ∧ t<b)) : cost T raw a b=0 := by
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun t ht => by rw [if_neg (h t ht)]

lemma increasing {n x y : ℕ} (h : x ≤ y) (hy : y ≤ n/2) :
    n.choose x ≤ n.choose y := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hy)

lemma fold_choose {n x : ℕ} (hx : x≤n) : n.choose x=n.choose (min x (n-x)) := by
  rcases le_total x (n-x) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.choose_symm hx]

theorem midpoint {a b t u : ℕ} (ht : a<t ∧ t<b) (hu : a<u ∧ u<b)
    (h : min (t-a) (b-t) ≤ min (u-a) (b-u)) :
    need a b t ≤ need a b u := by
  apply bits_mono
  rw [fold_choose (show t-a≤b-a by omega),fold_choose (show u-a≤b-a by omega)]
  exact increasing (by omega) (by omega)

theorem nearest (T : Finset ℕ) (a b u : ℕ) (hu : u∈T) (hi : a<u ∧ u<b)
    (h : ∀ t ∈ T, a<t ∧ t<b → min (t-a) (b-t) ≤ min (u-a) (b-u)) :
    cost T false a b=need a b u := by
  apply le_antisymm
  · refine Finset.sup_le fun t ht => ?_
    by_cases he : a<t ∧ t<b
    · rw [if_pos he];exact midpoint he hi (h t ht he)
    rw [if_neg he]; exact Nat.zero_le _
  · have e := le_sup (s:=T)
      (f:=fun t => if a<t ∧ t<b then (if false then b-a else need a b t) else 0) hu
    simp only [if_pos hi] at e
    exact e
end E84.Plan
