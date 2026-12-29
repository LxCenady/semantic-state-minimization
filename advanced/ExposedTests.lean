import ExposedClasses

/-! Finite tests for circulation equivalence and strict exposure. The
equality test uses one potential per vertex. The exposure test is a
rational linear feasibility problem with unit margins. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset SSM.CycleDefect Elim
variable {Q A J : Type} [Fintype Q] [Fintype A] (d : System Q A J) (i j : J)

theorem equivalent_linear :
    d.Equivalent i j ↔ ∃ u : Q → ℚ, ∀ p a,
      (d.gain i j (p,a):ℚ) = u p - u (d.step p a) := by
  rw [equiv_iff]
  constructor
  · intro h
    refine ⟨fun p => (d.potential p i:ℚ)-d.potential p j,?_⟩
    intro p a
    have g := d.gadget_diff p a i
    rw [h,h,d.gadget_diff p a j] at g
    unfold gain
    simp only
    exact_mod_cast (show d.weight p a i - d.weight p a j =
      d.potential p i - d.potential p j -
        (d.potential (d.step p a) i - d.potential (d.step p a) j) by omega)
  · rintro ⟨u,eq⟩ x
    have t (p : Q) (w : List A) : (d.total p w i:ℚ) - d.total p w j =
        u p - u (run d.step p w) := by
      induction w generalizing p with
      | nil => simp [total,score,run]
      | cons a w ih =>
        have step := eq p a
        simp only [gain,Int.cast_sub] at step
        change ((d.weight p a i + d.total (d.step p a) w i : ℤ):ℚ) -
          ((d.weight p a j + d.total (d.step p a) w j : ℤ):ℚ) = _
        rw [Int.cast_add,Int.cast_add,run]
        linarith [ih (d.step p a)]
    have g := t d.o x.word
    rw [x.closed,sub_self] at g
    exact_mod_cast sub_eq_zero.mp g

variable [Fintype J]

def rivals := univ.filter fun j => ¬d.Equivalent i j

def positiveRow (e : Q × A) : Row (Q × A) := ((unitRow e).1,1)

def strictRows : Finset (Row (Q × A)) := d.rows i (d.rivals i) ∪ univ.image positiveRow

theorem image_size {E U T B : Type} [DecidableEq B] [Fintype E] [Fintype U] [Fintype T]
    (f g : E → B) (l r : U → B) (k : T → B) (W : Finset T) :
    ((((univ.image f ∪ univ.image l) ∪ univ.image r) ∪ W.image k) ∪ univ.image g).card ≤
      2 * Fintype.card E + 2 * Fintype.card U + Fintype.card T := by
  have step {α : Type} [Fintype α] (s : Finset B) (f : α → B) :
      (s ∪ univ.image f).card ≤ s.card + Fintype.card α :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_le_univ _)) _)
  refine (step _ g).trans ?_
  have w : (W.image k).card ≤ Fintype.card T := card_image_le.trans (card_le_univ _)
  have z : (univ.image f).card ≤ Fintype.card E := card_image_le.trans (card_le_univ _)
  have a := (step (univ.image f) l).trans (Nat.add_le_add_right z _)
  have b := (step _ r).trans (Nat.add_le_add_right a _)
  have c := (card_union_le _ _).trans (Nat.add_le_add b w)
  exact (Nat.add_le_add_right c _).trans (by omega)

theorem strict_size : (d.strictRows i).card ≤
    2*(Fintype.card Q*Fintype.card A) + 2*Fintype.card Q + Fintype.card J := by
  rw [← Fintype.card_prod]
  exact image_size unitRow positiveRow (fun q => (d.incidence q,0)) (fun q => (-d.incidence q,0))
    (fun j => (d.gain i j,1)) (d.rivals i)

theorem exposed_linear :
    d.Exposed i ↔ ∃ x : Q × A → ℚ, ∀ r ∈ d.strictRows i, (r.2:ℚ) ≤ sumAt univ x r := by
  constructor
  · rintro ⟨x,flow,pos,win⟩
    have ok : ∀ r ∈ d.strictRows i, RealOK x r := by
      intro r hr
      rcases mem_union.mp hr with h|h
      · exact d.real_rows flow (fun j hj => win j (mem_filter.mp hj).2) _ h
      · obtain ⟨e,_,rfl⟩ := mem_image.mp h
        simpa [RealOK,positiveRow,unitRow,ite_mul] using And.intro (pos e).le (pos e)
    obtain ⟨y,hy⟩ := Elim.realize _ _ ok
    refine ⟨fun e => (y e:ℚ),fun r hr => ?_⟩
    unfold sumAt
    have b := Int.cast_le (R:=ℚ) |>.mpr (hy r hr)
    simpa [Int.cast_sum] using b
  · rintro ⟨x,h⟩
    have ok : ∀ r ∈ d.strictRows i, RealOK (fun e => (x e:ℝ)) r := by
      intro r hr
      have e : (r.2:ℝ) ≤ ∑ a, (r.1 a:ℝ) * x a := by
        have g := h r hr
        unfold sumAt at g
        exact_mod_cast g
      exact ⟨(Nat.cast_nonneg _).trans e,fun p => (by exact_mod_cast p : (0:ℝ) < r.2).trans_le e⟩
    obtain ⟨y,hy⟩ := Elim.realize _ _ ok
    obtain ⟨w,_,good⟩ := d.win_loop (i:=i) (L:=d.rivals i)
      (fun r hr => hy r (mem_union_left _ hr))
    exact d.exposed_of_strict (w:=w) (fun j ne => good j (mem_filter.mpr ⟨mem_univ _,ne⟩))

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.equivalent_linear
#print axioms SSM.Exposed.System.exposed_linear
