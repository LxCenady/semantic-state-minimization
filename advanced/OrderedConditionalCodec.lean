import OrderedConditionalStage
import Mathlib.SetTheory.Cardinal.Finite

/-! Executable conditional codec for every known old answer, including
the empty word. Impossible old answers have count zero. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def stages : List (A × ℕ) → Pattern A B → ℕ
  | [], _ => 1
  | (a,n)::ds, s => total a (stages ds) s n

def rank : List (A × ℕ) → Pattern A B → List B → ℕ
  | [], _, _ => 0
  | (a,n)::ds, s, y =>
    let v := y.take (n+1)
    let t := (follow s ((compress v).map (Prod.mk a))).getD []
    encodeStage a (stages ds) s n v t (rank ds t (y.drop (n+1)))

def unrank : List (A × ℕ) → Pattern A B → ℕ → List B
  | [], _, _ => []
  | (a,n)::ds, s, r =>
    let p := decodeStage a (stages ds) s n r
    p.1 ++ unrank ds p.2.1 p.2.2

theorem rank_cons (a : A) (n : ℕ) (ds : List (A × ℕ)) (s t : Pattern A B) (v z : List B)
    (len : v.length = n+1) (h : follow s ((compress v).map (Prod.mk a)) = some t) :
    rank ((a,n)::ds) s (v++z) = encodeStage a (stages ds) s n v t (rank ds t z) := by
  have h₁ : take (n+1) (v++z) = v := len ▸ take_left (l₂:=z)
  have h₂ : drop (n+1) (v++z) = z := len ▸ drop_left (l₁:=v)
  simp only [rank,h₁,h₂,h,Option.getD_some]

variable [Fintype B]

theorem rank_ok (ds : List (A × ℕ)) (s : Pattern A B) (y : List B)
    (hg : Good ds) (hy : Compat s (old ds) y) :
    rank ds s y < stages ds s ∧ unrank ds s (rank ds s y) = y := by
  induction ds generalizing s y with
  | nil =>
    have e := hy.1
    simp [old] at e
    subst y
    exact ⟨Nat.zero_lt_one,rfl⟩
  | cons p ds ih =>
    obtain ⟨a,n⟩ := p
    obtain ⟨v,z,t,rfl,len,h,hz⟩ := (compat_cons _ _ _ _ _ hg).mp hy
    obtain ⟨lo,inv⟩ := ih _ _ hg.2 hz
    obtain ⟨b,eq⟩ := encode_stage_ok a (stages ds) s n v t _ len h lo
    rw [rank_cons _ _ _ _ _ _ _ len h,stages]
    refine ⟨b,?_⟩
    simp only [unrank,eq,inv]

theorem unrank_ok (ds : List (A × ℕ)) (s : Pattern A B) (r : ℕ)
    (hg : Good ds) (hr : r < stages ds s) :
    Compat s (old ds) (unrank ds s r) ∧ rank ds s (unrank ds s r) = r := by
  induction ds generalizing s r with
  | nil =>
    rw [stages] at hr
    simp [unrank,old,Compat,compress,rank,show r = 0 by omega]
  | cons p ds ih =>
    obtain ⟨a,n⟩ := p
    rw [stages] at hr
    obtain ⟨v,t,l,eq,len,h,hl,inv⟩ := decode_stage_ok a (stages ds) s n r hr
    obtain ⟨hz,he⟩ := ih t l hg.2 hl
    simp only [unrank,eq]
    rw [compat_cons _ _ _ _ _ hg,rank_cons _ _ _ _ _ _ _ len h,he,inv]
    exact ⟨⟨v,_,t,rfl,len,h,hz⟩,rfl⟩

def count (s : Pattern A B) (x : List A) := stages (plan x) s

omit [Fintype B] in
theorem compat_plan (s : Pattern A B) (x : List A) (y : List B) :
    Compat s (old (plan x)) y ↔ Compat s x y := by rw [(plan_ok x).1]

def codec (s : Pattern A B) (x : List A) : {y // Compat s x y} ≃ Fin (count s x) where
  toFun y := ⟨rank (plan x) s y.val,(rank_ok _ _ _ (plan_ok x).2
    ((compat_plan _ _ _).mpr y.property)).1⟩
  invFun r := ⟨unrank (plan x) s r.val,(compat_plan _ _ _).mp
    (unrank_ok _ _ _ (plan_ok x).2 r.isLt).1⟩
  left_inv y := Subtype.ext (rank_ok _ _ _ (plan_ok x).2 ((compat_plan _ _ _).mpr y.property)).2
  right_inv r := Fin.ext (unrank_ok _ _ _ (plan_ok x).2 r.isLt).2

theorem count_eq (s : Pattern A B) (x : List A) :
    Nat.card {y // Compat s x y} = count s x := by
  rw [Nat.card_congr (codec s x),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem count_pos (s : Pattern A B) (x : List A) :
    0 < count s x ↔ ∃ y, Compat s x y := by
  constructor
  · intro h
    exact ⟨_,((codec s x).symm ⟨0,h⟩).property⟩
  · rintro ⟨y,hy⟩
    exact Nat.zero_lt_of_lt ((codec s x) ⟨y,hy⟩).isLt

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.codec
#print axioms SSM.OrderedWorkload.Conditional.count_eq
#print axioms SSM.OrderedWorkload.Conditional.count_pos
