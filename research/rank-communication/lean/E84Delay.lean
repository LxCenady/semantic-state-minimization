import E84Order
open Real Finset
noncomputable section
namespace E84

/-- Unlike Codes, the encoder cannot choose a different initial state. -/
theorem fixed_price {α β ι Z : Type} [DecidableEq β] [DecidableEq Z] [Inhabited β]
    (s : Finset α) (F : ι → α → β) (z : α → Z) (B : ℕ) :
    (∃ send : α → ι → Fin (2^B), ∃ read : Z → ι → Fin (2^B) → β,
      ∀ x ∈ s,∀ i,read (z x) i (send x i)=F i x)
    ↔ ∀ a i,bits ((s.filter fun x => z x=a).image (F i)).card ≤ B := by
  classical
  simp only [fits]
  constructor
  · rintro ⟨e,d,h⟩ a i
    refine le_trans (card_le_card (t:=univ.image (d a i)) ?_) (card_image_le.trans (by simp))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hz⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨e x i,mem_univ _,hz ▸ h x hs i⟩
  · intro h
    let A := fun a i => (s.filter fun x => z x=a).image (F i)
    have ha : ∀ a i, EncodableAt (A a i) B := fun a i =>
      (encodable_iff _ _).mpr (fits.mpr (h a i))
    unfold EncodableAt at ha
    choose e d hd using ha
    have hm : ∀ x ∈ s, ∀ i, F i x ∈ A (z x) i :=
      fun x hx i => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
    refine ⟨fun x i => if hx : x ∈ s then e (z x) i ⟨F i x,hm x hx i⟩ else ⟨0,by positivity⟩,
      fun a i y => (d a i y).getD default,?_⟩
    intro x hx i
    simp only [dif_pos hx,hd,Option.getD_some]

variable {n K L S B : ℕ}

theorem exact_endpoints (f : Fin n → Fin K) (hn : 0<n) (hf : ∀ j,0<mult f j)
    (h : Codes univ (requests f) S B) :
    let p := freq f
    κ * exp (- ((S:ℝ)+defect (n.factorial/den f) n K p)*log 2/n)
      - (∑ j ∈ range K, p j * p j)/(2*log 2)
      ≤ (1-(p 0+p (K-1))/2)*B/n := by
  have hd : 0<den f := prod_pos fun _ _ => Nat.factorial_pos _
  rw [← shape_card f,Nat.mul_div_cancel _ hd]
  exact finite_converse (profile hn hf) (orbit_ne f) (endpoint_capacity f h)

theorem extension_ratio (f : Fin n → Fin K) (g : Fin K → Fin L)
    (z : Fin n → Fin L) (hz : z ∈ orbit (g ∘ f)) :
    (orbit (g ∘ f)).card * ((orbit f).filter fun x => g ∘ x=z).card = (orbit f).card := by
  have hd : 0<den f := prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hd
  rw [Nat.mul_assoc,refine_fiber f g z hz,shape_card,shape_card]

theorem defer (f : Fin n → Fin K) (g : Fin K → Fin L)
    (z : Fin n → Fin L) (hz : z ∈ orbit (g ∘ f)) :
    let a := bits (orbit (g ∘ f)).card
    let b := bits ((orbit f).filter fun x => g ∘ x=z).card
    let c := bits (orbit f).card
    c ≤ a+b ∧ a+b ≤ c+1 := by
  let v := ((orbit f).filter fun x => g ∘ x=z).card
  have hp : 0<v := Nat.pos_of_mul_pos_left
    (show 0<(orbit (g ∘ f)).card*v by rw [show v=_ from rfl,extension_ratio f g z hz];exact (orbit_ne f).card_pos)
  constructor
  · apply fits.mpr
    rw [← extension_ratio f g z hz,pow_add]
    exact Nat.mul_le_mul (bits_le _) (bits_le _)
  · have h := rounding_pair (orbit_ne (g ∘ f)).card_pos hp
    unfold v at h
    rwa [extension_ratio f g z hz] at h
end E84
