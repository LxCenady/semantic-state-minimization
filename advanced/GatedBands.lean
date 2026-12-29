import GatedShape

/-! A bijection for the digit bands in the count following Theorem 9.
Unassigned coordinates are indexed by H. On the other coordinates the
remaining vector has a canonical zero, and k digits have been assigned. -/
namespace SSM.Gated.Bands
noncomputable section
open scoped Classical
open Finset
variable {d : ℕ}

structure Scale where
  p : ℕ → ℕ
  mono : Antitone p

def over (z : Fin d → ℕ) (q : ℕ) := univ.filter fun i => q < z i

theorem mem_over {z : Fin d → ℕ} {i : Fin d} {q : ℕ} : i ∈ over z q ↔ q < z i := by
  simp [over]

namespace Scale
variable (g : Scale) (H : Finset (Fin d)) (j k : ℕ)

def Good (z : Fin d → ℕ) := (∀ i, z i ≤ g.p j) ∧ (∀ i ∉ H, z i = 0) ∧
  ∀ t, j < t → k + (over z (g.p t)).card ≤ t

abbrev Completion := {z : Fin d → ℕ // g.Good H j k z}

def finiteCompletion : Fintype (g.Completion H j k) :=
  Fintype.ofInjective
    (fun z i => (⟨z.val i,Nat.lt_succ_of_le (z.property.1 i)⟩ : Fin (g.p j+1)))
    (fun _ _ eq => Subtype.ext (funext fun i => congrArg Fin.val (congrFun eq i)))

attribute [instance] finiteCompletion

def choices := H.powerset.filter (fun S => k+S.card ≤ j+1)

theorem mem_choices {S : Finset (Fin d)} :
    S ∈ choices H j k ↔ S ⊆ H ∧ k+S.card ≤ j+1 := by
  simp [choices]

abbrev Piece (S : Finset (Fin d)) :=
  (S → Fin (g.p j-g.p (j+1))) × g.Completion (H \ S) (j+1) (k+S.card)

def combine (S : Finset (Fin d)) (a : g.Piece H j k S) (i : Fin d) : ℕ :=
  if hi : i ∈ S then g.p (j+1)+1 + (a.1 ⟨i,hi⟩).val else a.2.val i

theorem over_combine (S : Finset (Fin d)) (a : g.Piece H j k S) (q : ℕ)
    (hq : q ≤ g.p (j+1)) :
    over (g.combine H j k S a) q = S ∪ over a.2.val q := by
  ext i
  rw [mem_over,mem_union,mem_over]
  by_cases hi : i ∈ S
  · simp only [combine,dif_pos hi]
    exact iff_of_true (by omega) (Or.inl hi)
  · simp [combine,hi]

theorem first_band (S : Finset (Fin d)) (a : g.Piece H j k S) :
    over (g.combine H j k S a) (g.p (j+1)) = S := by
  rw [g.over_combine H j k S a _ le_rfl]
  have e : over a.2.val (g.p (j+1)) = ∅ := by
    ext i
    simp [mem_over,a.2.property.1]
  simp [e]

theorem over_card (S : Finset (Fin d)) (a : g.Piece H j k S) (q : ℕ)
    (hq : q ≤ g.p (j+1)) :
    (over (g.combine H j k S a) q).card = S.card + (over a.2.val q).card := by
  rw [g.over_combine H j k S a q hq,card_union_of_disjoint]
  rw [disjoint_left]
  intro i hi hx
  have e := a.2.property.2.1 i (by simp [hi])
  have := mem_over.mp hx
  omega

theorem combine_good (S : choices H j k) (a : g.Piece H j k S.val) :
    g.Good H j k (g.combine H j k S.val a) := by
  obtain ⟨sub,cap⟩ := (mem_choices H j k).mp S.property
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold combine
    split
    next hi =>
      have := (a.1 ⟨i,hi⟩).isLt
      omega
    next => exact (a.2.property.1 i).trans (g.mono (Nat.le_succ _))
  · intro i hi
    have ne : i ∉ S.val := fun h => hi (sub h)
    simp [combine,ne,a.2.property.2.1 i (by simp [hi])]
  · intro t ht
    rcases eq_or_lt_of_le (show j+1 ≤ t from ht) with e|lt
    · subst t
      rwa [g.first_band]
    · rw [g.over_card H j k S.val a _ (g.mono lt.le),← add_assoc]
      exact a.2.property.2.2 t lt

abbrev Split := Σ S : choices H j k, g.Piece H j k S.val

def join (w : g.Split H j k) : g.Completion H j k :=
  ⟨_,g.combine_good H j k w.1 w.2⟩

theorem join_injective : Function.Injective (g.join H j k) := by
  rintro ⟨S,a⟩ ⟨T,b⟩ eq
  have h := congrArg Subtype.val eq
  change g.combine H j k S.val a = g.combine H j k T.val b at h
  have same : S = T := by
    apply Subtype.ext
    rw [← g.first_band H j k _ a,h,g.first_band]
  subst T
  suffices a = b by rw [this]
  apply Prod.ext
  · funext i
    have hi := congrFun h i.val
    simp only [combine,dif_pos i.property,add_right_inj] at hi
    exact Fin.ext hi
  · apply Subtype.ext
    funext i
    by_cases hi : i ∈ S.val
    · rw [a.2.property.2.1 i (by simp [hi]),b.2.property.2.1 i (by simp [hi])]
    · simpa [combine,hi] using congrFun h i

def tail (z : Fin d → ℕ) (S : Finset (Fin d)) (i : Fin d) := if i ∈ S then 0 else z i

theorem tail_good (z : g.Completion H j k) (S : Finset (Fin d))
    (eq : S = over z.val (g.p (j+1))) :
    g.Good (H \ S) (j+1) (k+S.card) (tail z.val S) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simp [tail,hi]
    · have le : z.val i ≤ g.p (j+1) := le_of_not_gt (fun h => hi (eq ▸ mem_over.mpr h))
      simp [tail,hi,le]
  · intro i hi
    by_cases h : i ∈ S
    · simp [tail,h]
    · have ne : i ∉ H := fun a => hi (mem_sdiff.mpr ⟨a,h⟩)
      simp [tail,h,z.property.2.1 i ne]
  · intro t ht
    have sub : S ⊆ over z.val (g.p t) := by
      intro i hi
      rw [eq] at hi
      exact mem_over.mpr ((g.mono ht.le).trans_lt (mem_over.mp hi))
    have dif : over (tail z.val S) (g.p t) = over z.val (g.p t) \ S := by
      ext i
      by_cases hi : i ∈ S <;> simp [mem_over,tail,hi]
    rw [dif,card_sdiff sub]
    have := z.property.2.2 t (by omega)
    have := card_le_card sub
    omega

theorem join_surjective : Function.Surjective (g.join H j k) := by
  intro z
  let S := over z.val (g.p (j+1))
  have member : S ∈ choices H j k := by
    refine (mem_choices H j k).mpr ⟨?_,z.property.2.2 _ (Nat.lt_succ_self j)⟩
    intro i hi
    by_contra h
    have := mem_over.mp hi
    rw [z.property.2.1 i h] at this
    omega
  let digits (i : S) : Fin (g.p j-g.p (j+1)) :=
    ⟨z.val i.val - (g.p (j+1)+1),by
      have := mem_over.mp i.property
      have := z.property.1 i.val
      omega⟩
  let rest : g.Completion (H \ S) (j+1) (k+S.card) := ⟨_,g.tail_good H j k z S rfl⟩
  refine ⟨⟨⟨S,member⟩,digits,rest⟩,Subtype.ext ?_⟩
  funext i
  change g.combine H j k S (digits,rest) i = z.val i
  by_cases hi : i ∈ S
  · simp only [combine,dif_pos hi,digits]
    exact Nat.add_sub_of_le (mem_over.mp hi)
  · simp [combine,hi,rest,tail]

theorem split_card :
    Fintype.card (g.Completion H j k) =
    ∑ S : choices H j k, (g.p j - g.p (j+1)) ^ S.val.card *
      Fintype.card (g.Completion (H \ S.val) (j+1) (k+S.val.card)) := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ ⟨g.join_injective H j k,g.join_surjective H j k⟩)]
  simp only [Split,Piece,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe]

end Scale
end
end SSM.Gated.Bands
#print axioms SSM.Gated.Bands.Scale.split_card
