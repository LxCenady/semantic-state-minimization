import GatedBands

/-! The recurrence after Theorem 9, including the terminal band. -/
namespace SSM.Gated.Bands
noncomputable section
open scoped Classical
open Finset
variable {d b m j k r : ℕ}

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,sum_range_succ]

namespace Scale
variable (g : Scale)

/-- The extra argument r is the number of remaining digit bands.
The arithmetic form is suitable for kernel evaluation. -/
def count (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | r+1, j, k =>
    sumN (fun a => ((d-k).descFactorial a / a.factorial) *
      (g.p j - g.p (j+1))^a * count d r (j+1) (k+a)) (min d (j+1)-k+1)

theorem count_step :
    g.count d (r+1) j k =
    ∑ a ∈ range (min d (j+1)-k+1), (d-k).choose a * (g.p j - g.p (j+1))^a *
      g.count d r (j+1) (k+a) := by
  rw [count,sumN_eq]
  simp only [Nat.choose_eq_descFactorial_div_factorial]

theorem group_choices (H : Finset (Fin d)) (size : H.card+k = d) (valid : k ≤ j)
    (f : ℕ → ℕ) :
    ∑ S : choices H j k, f S.val.card =
    ∑ a ∈ range (min d (j+1)-k+1), (d-k).choose a * f a := by
  have maps : ∀ S ∈ choices H j k, S.card ∈ range (min d (j+1)-k+1) := by
    intro S h
    obtain ⟨sub,c⟩ := (mem_choices H j k).mp h
    rw [mem_range]
    have := card_le_card sub
    omega
  rw [← sum_subtype (choices H j k) (fun _ => Iff.rfl) (fun S => f S.card),
      ← sum_fiberwise_of_maps_to (g:=Finset.card) maps]
  refine sum_congr rfl ?_
  intro a ha
  rw [mem_range] at ha
  have eq : (choices H j k).filter (fun S => S.card = a) = H.powersetCard a := by
    ext S
    rw [mem_filter,mem_choices,mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨sub,e⟩
      exact ⟨⟨sub,by omega⟩,e⟩
  rw [eq]
  calc
    _ = ∑ _S ∈ H.powersetCard a, f a :=
      sum_congr rfl fun _ h => congrArg f (mem_powersetCard.mp h).2
    _ = _ := by rw [sum_const,card_powersetCard,smul_eq_mul,show H.card = d-k by omega]

theorem count_correct (r : ℕ) (H : Finset (Fin d)) (size : H.card+k = d)
    (valid : k ≤ j) (stop : g.p (j+r) = 0) :
    Fintype.card (g.Completion H j k) = g.count d r j k := by
  induction r generalizing H j k with
  | zero =>
    simp only [Nat.add_zero] at stop
    rw [count,Fintype.card_eq_one_iff]
    have empty (q : ℕ) : over (fun _ : Fin d => 0) q = ∅ := by ext; simp [mem_over]
    refine ⟨⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ => rfl,?_⟩,?_⟩
    · intro t ht
      simp [empty,valid.trans ht.le]
    · intro z
      exact Subtype.ext (funext fun i => Nat.eq_zero_of_le_zero (stop ▸ z.property.1 i))
  | succ r ih =>
    rw [g.split_card,count_step]
    have eq := group_choices H size valid
      (fun a => (g.p j - g.p (j+1))^a * g.count d r (j+1) (k+a))
    simp only [← mul_assoc] at eq
    rw [← eq]
    refine sum_congr rfl ?_
    intro S _
    obtain ⟨sub,hk⟩ := (mem_choices H j k).mp S.property
    have card := card_le_card sub
    have eq' : (H \ S.val).card + (k+S.val.card) = d := by rw [card_sdiff sub]; omega
    rw [ih _ eq' hk (by rwa [show j+1+r = j+(r+1) by omega])]

end Scale

def geometric (m : ℕ) (hb : 0 < b) : Scale where
  p j := m / b^j
  mono _ _ le := Nat.div_le_div_left (Nat.pow_le_pow_right hb le) (pow_pos hb _)

theorem start_iff (hb : 0 < b) (z : Fin d → ℕ) :
    Fits b m z ↔ (geometric m hb).Good univ 0 0 z := by
  have e (j : ℕ) : over z ((geometric m hb).p j) = above b m z j := by
    ext i
    simp only [mem_over,geometric,above,mem_filter,mem_univ,true_and]
    rw [← not_le,← not_le,Nat.le_div_iff_mul_le (pow_pos hb j),mul_comm]
  constructor
  · intro h
    refine ⟨fun i => by simpa [geometric] using h.bound i,by simp,?_⟩
    intro t _
    rw [e,zero_add]
    exact (fits_iff z).mp h t
  · intro h
    rw [fits_iff]
    intro t
    by_cases ht : 0 < t
    · simpa only [e,zero_add] using h.2.2 t ht
    · have h0 : t = 0 := by omega
      have small (i) : z i ≤ m := by simpa [geometric] using h.1 i
      have emp : above b m z 0 = ∅ := by ext; simp [above,small]
      simp [h0,emp]

/-- Any stopping band with zero upper limit works, including the first. -/
theorem count_states (d m : ℕ) (hb : 0 < b) (L : ℕ) (stop : m / b^L = 0) :
    Fintype.card (States d b m) = (geometric m hb).count d L 0 0 := by
  let e : States d b m ≃ (geometric m hb).Completion univ 0 0 :=
    Equiv.subtypeEquivRight fun z => start_iff hb z
  rw [Fintype.card_congr e]
  exact (geometric m hb).count_correct L _ (by simp) le_rfl (by simpa [geometric] using stop)

end
end SSM.Gated.Bands
#print axioms SSM.Gated.Bands.count_states
