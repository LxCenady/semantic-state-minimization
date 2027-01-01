import E84ColorCuts
open Finset Filter Topology
noncomputable section
namespace E84.Color
variable {n m b : ℕ} {f : Fin n → Fin m}

def possible (f : Fin n → Fin m) (b : ℕ) : Prop :=
  ∃ send : Ranking n → Fin (n+1) → Fin (2^b),
  ∃ read : (Fin n → Fin m) → Fin (n+1) → Fin (2^b) → Fin n → Bool,
    ∀ (σ : Ranking n) t, read (f ∘ σ) t (send σ t)=answer t.val σ

lemma characterization (f : Fin n → Fin m) (b : ℕ) :
    possible f b ↔ ∀ t≤n,bits (∏ j,split f t j) ≤ b := by
  classical
  let z := fun σ : Ranking n => f ∘ σ
  have he : possible f b ↔ ∀ a (t : Fin (n+1)), bits (outputs f a t.val).card ≤ b := by
    simpa only [possible,ask,z,mem_univ,forall_true_left,outputs,S]
      using fixed_price univ (ask n) z b
  rw [he]
  constructor
  · intro hp t ht
    obtain ⟨a,ha⟩ := orbit_ne f
    rw [← answer_count ha]
    exact hp a ⟨t,Nat.lt_succ_of_le ht⟩
  intro h a t
  by_cases ha : a ∈ orbit f
  · rw [answer_count ha]
    exact h _ (Nat.le_of_lt_succ t.isLt)
  have hh : outputs f a t.val = ∅ := by
    by_contra hn
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨σ,hσ,_⟩ := mem_image.mp hu
    exact ha (mem_image.mpr ⟨σ,mem_univ _,(mem_filter.mp hσ).2⟩)
  rw [hh,card_empty,fits]
  exact Nat.zero_le _

theorem lower (hp : possible f b) : ∀ j,∀ k ≤ mult f j,bits ((mult f j).choose k) ≤ b := by
  intro j k hk
  obtain ⟨t,ht,h⟩ := visits f j k hk
  rw [← h]
  exact (bits_mono (factor_le f t j)).trans ((characterization f b).mp hp t ht)

theorem upper (hf : Monotone f)
    (h : ∀ j,∀ k≤mult f j,bits ((mult f j).choose k) ≤ b) : possible f b := by
  rw [characterization]
  intro t ht
  rcases lt_or_eq_of_le ht with hu|rfl
  · rw [only_one hf hu]
    exact h _ _ (hit_le ..)
  have e : ∀ j,split f t j=1 := fun j => by
    rw [split,hits_all (fun i _ => i.isLt),Nat.choose_self]
  simp [e]

/-- Contiguous balanced colors are minimax even over all public, possibly
interleaved rank-to-color functions applied identically to every row. -/
theorem minimax (n b : ℕ) {m : ℕ} (hm : 0<m) :
    (∃ f : Fin n → Fin m,possible f b) ↔
    Bucket.center (Bucket.widest n m) ≤ b := by
  rw [← Bucket.minimax n b hm]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨mult f,by simpa [mult] using sum_card_fiberwise_eq_card_filter univ univ f,lower hf⟩
  rintro ⟨r,hr,he⟩
  obtain ⟨f,hf⟩ := histogram_exists hr
  refine ⟨f ∘ Tuple.sort f,upper (Tuple.monotone_sort f) ?_⟩
  intro j
  rw [mult_perm,hf]
  exact he j

theorem saving {b : ℕ → ℕ} (hm : Tendsto (scale (Bucket.budget b)) atTop atTop)
    (h0 : Tendsto (rate (Bucket.budget b)) atTop (𝓝 0)) {B : ℕ → ℕ}
    (hB : ∀ n r,B n ≤ r ↔ ∃ f : Fin n → Fin (2^(b n)),possible f r) :
    Tendsto (fun n => 1-(optimal n (n*b n):ℝ)/(B n:ℝ)) atTop (𝓝 (1-κ)) := by
  have he : B=Bucket.flat b := by
    funext n
    have h (r : ℕ) := (hB n r).trans (minimax n r (by positivity))
    exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  rw [he]
  exact Bucket.saving_limit hm h0
def minimum (n m : ℕ) := Bucket.center (Bucket.widest n m)

theorem opt_iff (n b : ℕ) {m : ℕ} (hm : 0<m) :
    minimum n m ≤ b ↔ ∃ f : Fin n → Fin m, possible f b :=
  (minimax n b hm).symm

theorem relative {b : ℕ → ℕ} (hm : Tendsto (scale (Bucket.budget b)) atTop atTop)
    (h0 : Tendsto (rate (Bucket.budget b)) atTop (𝓝 0)) :
    Tendsto (fun n => (optimal n (n*b n):ℝ)/(minimum n (2^(b n)):ℝ)) atTop (𝓝 κ) :=
  Bucket.relative_limit hm h0

end E84.Color
