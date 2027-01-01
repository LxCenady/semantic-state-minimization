import Upper
import Compile
noncomputable section
open Finset
namespace FDStar
variable {V : Type} [Fintype V] [DecidableEq V]
variable (s p : Equiv.Perm V)

def star (x : V) : Finset V := {x,s x,p x}
def pool (R : Finset V) := univ.filter fun x => star s p x ⊆ R
def incoming (R : Finset V) := R ∪ R.image s.symm ∪ R.image p.symm

omit [Fintype V] in
lemma incoming_size (R : Finset V) : (incoming s p R).card ≤ 3*R.card := by
  unfold incoming
  have h1 := card_union_le R (R.image s.symm)
  have h2 := card_union_le (R ∪ R.image s.symm) (R.image p.symm)
  rw [card_image_of_injective _ s.symm.injective] at h1
  rw [card_image_of_injective _ p.symm.injective] at h2
  omega

omit [Fintype V] in
lemma edge {R : Finset V} {x y : V} (hy : y ∈ star s p x) (hr : y ∈ R) :
    x ∈ incoming s p R := by
  simp only [star,mem_insert,mem_singleton] at hy
  unfold incoming
  rcases hy with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ hr)
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hr,s.symm_apply_apply _⟩))
  · exact mem_union_right _ (mem_image.mpr ⟨_,hr,p.symm_apply_apply _⟩)

lemma lost (R T : Finset V) :
    (pool s p R).card ≤ (pool s p (R \ T)).card + 3*T.card := by
  have sub : pool s p R ⊆ pool s p (R \ T) ∪ incoming s p T := by
    intro x hx
    by_cases h : x ∈ incoming s p T
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, fun y hy =>
      mem_sdiff.mpr ⟨(mem_filter.mp hx).2 hy,fun ht => h (edge s p hy ht)⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (incoming_size s p T) _))

omit [Fintype V] in
lemma star_bound (x : V) : (incoming s p (star s p x)).card ≤ 9 := by
  have ht : (star s p x).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  exact le_trans (incoming_size s p _) (by omega)

omit [Fintype V] in
lemma avoid {x y : V} (h : y ∉ incoming s p (star s p x)) :
    Disjoint (star s p x) (star s p y) :=
  disjoint_left.mpr (fun _ ha hb => h (edge _ _ hb ha))

omit [Fintype V] in
lemma triple (R : Finset V) (hr : 18 < R.card) :
    ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R,
      Disjoint (star s p x) (star s p y) ∧ Disjoint (star s p x) (star s p z) ∧
      Disjoint (star s p y) (star s p z) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < R.card)
  let T := fun a => incoming s p (star s p a)
  have h1 : ¬R ⊆ T x := fun h => (not_le.mpr hr) ((card_le_card h).trans
    ((star_bound s p _).trans (by decide)))
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h1
  have h2 : ¬R ⊆ T x ∪ T y := by
    intro h
    have ha := (card_le_card h).trans (card_union_le _ _)
    exact (not_le.mpr hr) (ha.trans (Nat.add_le_add (star_bound s p x) (star_bound s p y)))
  obtain ⟨z,hz,hz'⟩ := not_subset.mp h2
  simp only [mem_union,not_or] at hz'
  exact ⟨x,hx,y,hy,z,hz,avoid s p hy',avoid s p hz'.1,avoid s p hz'.2⟩

omit [Fintype V] [DecidableEq V] in
lemma bucket {T : Type} [Fintype T] [DecidableEq T] (f : V → T) (R : Finset V)
    (hr : Fintype.card T * 18 < R.card) :
    ∃ t, 18 < (R.filter fun x => f x = t).card := by
  apply Classical.byContradiction
  intro hn
  have h1 := sum_fiberwise R f (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h1
  have h (t : T) : (R.filter fun x => f x = t).card ≤ 18 := le_of_not_gt fun ht => hn ⟨t,ht⟩
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [h1] at hh
  exact (not_le.mpr hr) (by simpa using hh)
end FDStar
