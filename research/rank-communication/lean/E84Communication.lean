import E84Protocol
import E84Projection
import E84Sharp

/-! From cardinal capacities to actual total encoder and decoder functions,
including empty fibers and endpoint cuts. -/
open Finset Filter Topology
noncomputable section
namespace E84
variable {α β ι : Type} [DecidableEq β] [Inhabited β] {S B n r : ℕ}

def Codes (s : Finset α) (F : ι → α → β) (S B : ℕ) : Prop :=
  ∃ store : α → Fin (2^S), ∃ send : α → ι → Fin (2^B),
  ∃ read : Fin (2^S) → ι → Fin (2^B) → β,
  ∀ x ∈ s, ∀ i, read (store x) i (send x i) = F i x

theorem codes_iff (s : Finset α) (F : ι → α → β) :
    Codes s F S B ↔ ∃ z : α → Fin (2^S), ∀ a i,
      ((s.filter fun x => z x=a).image (F i)).card ≤ 2^B := by
  classical
  constructor
  · rintro ⟨z,e,d,h⟩
    refine ⟨z,fun a i => ?_⟩
    refine le_trans (card_le_card (t:=univ.image (d a i)) ?_) (card_image_le.trans (by simp))
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨hs,hz⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨e x i,mem_univ _,hz ▸ h x hs i⟩
  · rintro ⟨z,h⟩
    let A := fun a i => (s.filter fun x => z x=a).image (F i)
    have ha : ∀ a i, EncodableAt (A a i) B := fun a i =>
      (encodable_iff _ _).mpr (fits.mpr (h a i))
    unfold EncodableAt at ha
    choose e d hd using ha
    have hm : ∀ x ∈ s, ∀ i, F i x ∈ A (z x) i :=
      fun x hx i => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
    refine ⟨z,fun x i => if hx : x ∈ s then e (z x) i ⟨F i x,hm x hx i⟩ else ⟨0,by positivity⟩,
      fun a i y => (d a i y).getD default,?_⟩
    intro x hx i
    simp only [dif_pos hx,hd,Option.getD_some]

omit [Inhabited β] in
/-- Any r requests answered independently from the very same stored state. -/
theorem joint (s : Finset α) (F : ι → α → β) (q : Fin r → ι)
    (h : Codes s F S B) :
    bits (s.image (fun x i => F (q i) x)).card ≤ S+r*B := by
  classical
  obtain ⟨z,e,d,he⟩ := h
  let D := fun v : Fin (2^S) × (Fin r → Fin (2^B)) => fun i => d v.1 (q i) (v.2 i)
  rw [fits]
  refine le_trans (card_le_card (t:=univ.image D) ?_) (card_image_le.trans ?_)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(z x,fun i => e x (q i)),mem_univ _,funext fun i => he x hx _⟩
  · simp [Fintype.card_fun,pow_add,← pow_mul,Nat.mul_comm B r]

def ask (n : ℕ) (t : Fin (n+1)) : Ranking n → Fin n → Bool := answer t.val

theorem protocol_iff (n S B : ℕ) : Feasible n S B ↔ Codes univ (ask n) S B := by
  rw [codes_iff]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun a t => ?_⟩
    have hu := h a t.val (Nat.le_of_lt_succ t.isLt)
    rw [pre_rank] at hu
    exact hu
  · rintro ⟨z,h⟩
    refine ⟨z,fun a t ht => ?_⟩
    rw [pre_rank]
    exact h a ⟨t,Nat.lt_succ_of_le ht⟩

theorem optimal_characterization (n S B : ℕ) :
    optimal n S ≤ B ↔ Codes univ (ask n) S B := by
  rw [← protocol_iff]
  refine ⟨?_,optimal_le⟩
  intro he
  obtain ⟨z,h⟩ := optimal_works n S
  exact ⟨z,fun a t ht => (h a t ht).trans (Nat.pow_le_pow_right (by decide) he)⟩

/-- A sequence stated entirely in operational terms. -/
theorem sharp_operational {S B : ℕ → ℕ} (hm : Tendsto (scale S) atTop atTop)
    (h0 : Tendsto (rate S) atTop (𝓝 0))
    (hb : ∀ n b, B n ≤ b ↔ Codes univ (ask n) (S n) b) :
    Tendsto (fun n => rate S n * B n) atTop (𝓝 κ) := by
  have h : B = fun n => optimal n (S n) := by
    exact funext fun n => le_antisymm
      ((hb _ _).mpr ((optimal_characterization _ _ _).mp le_rfl))
      ((optimal_characterization _ _ _).mpr ((hb _ _).mp le_rfl))
  rw [h]
  exact sharp_limit hm h0
end E84
