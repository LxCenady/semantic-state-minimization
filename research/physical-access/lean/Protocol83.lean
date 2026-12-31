import Model83
import Family
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Group.Fin.Basic

/-!
The actual extremum of the positive fixed-width gap over finite tasks.
Upper bounds implement schedules on adaptive decision trees. The lower
bound embeds the intersecting-subset hard family and converts ANY valid
precommitted protocol for it to the local codes counted in E82.
-/

noncomputable section
open scoped Classical

namespace E83.Protocol
open E83.Model E82 Finset

def attainable (N K b : ℕ) (ρ : ℝ) : Set ℕ :=
  {s | ∃ T : Task, Allowed T N ρ ∧ gap T K b = s}

/-- Supremum of actual extra bits. The empty class has value zero. -/
def G (N K b : ℕ) (ρ : ℝ) : ℕ := sSup (attainable N K b ρ)

variable {N K b : ℕ} {ρ : ℝ}

theorem bounded : K*b ∈ upperBounds (attainable N K b ρ) := by
  rintro _ ⟨T, _, rfl⟩
  exact full_bound T K b

theorem full : G N K b ρ ≤ K*b := csSup_le' bounded

theorem gap_le {T : Task} (h : Allowed T N ρ) : gap T K b ≤ G N K b ρ :=
  le_csSup (show BddAbove (attainable N K b ρ) from ⟨_, bounded⟩) ⟨T, h, rfl⟩

theorem attained (h : ∃ T, Allowed T N ρ) :
    ∃ T, Allowed T N ρ ∧ gap T K b = G N K b ρ := by
  obtain ⟨T, ok⟩ := h
  exact Nat.sSup_mem (s := attainable N K b ρ) ⟨_, T, ok, rfl⟩ ⟨_, bounded⟩

theorem upper (hr : 0 < ρ) (t m : ℕ) (ht : 0 < t) (_hm : 0 < m)
    (hcost : (1 : ℝ) ≤ (t : ℝ) * ρ^K) (hsize : N^K < 2^m) :
    G N K b ρ ≤ Nat.clog 2 (t*m) := by
  apply csSup_le'
  rintro _ ⟨T, allowed, rfl⟩
  exact plan_bound allowed hr t m ht hcost hsize

variable {D l : ℕ}

/-- Page names and selectors are l-subsets of D plan IDs. An arbitrary
table of b-bit page contents, independent of the selector, is installed. -/
def hard (hd : 0 < D) (hle : l ≤ D) (b : ℕ) : Task :=
  letI : Nonempty (Fin D) := ⟨⟨0, hd⟩⟩
  letI : Nonempty (Family.Path D l) := Fintype.card_pos_iff.mp
    (by rw [Family.path_count]; exact Nat.choose_pos hle)
  { X := Family.Path D l × (Family.Path D l → Word b)
    H := Family.Path D l
    P := Family.Path D l
    V := Word b
    Y := Word b
    I := Fin D
    J := Family.Path D l
    header := Prod.fst
    data := Prod.snd
    target := fun x => x.2 x.1
    pages := Family.pages D l
    path := Family.want D l }

theorem hard_allowed (hd : 0 < D) (hle : l ≤ D) (b : ℕ)
    (hn : 2^D ≤ N) (hr : ρ * (D : ℝ) ≤ (l : ℝ)) :
    Allowed (hard hd hle b) N ρ := by
  constructor
  · change Fintype.card (Family.Path D l) ≤ N
    rw [Family.path_count]
    exact (Nat.choose_le_two_pow D l hd).le.trans hn
  · change Weighted.Guarantee (fun (p : Fin D) (j : Family.Path D l) =>
      Family.want D l j ⊆ Family.pages D l p) ρ
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
    · simpa using (Nat.cast_pos (α := ℝ)).mpr hd
    · intro j
      dsimp only
      rw [@sum_boole (Fin D) ℝ _ (fun p => Family.want D l j ⊆ Family.pages D l p)
        (fun _ => Classical.propDecidable _) univ]
      have freq : (@filter (Fin D) (fun p => Family.want D l j ⊆ Family.pages D l p)
          (fun _ => Classical.propDecidable _) univ).card = l := by
        refine Eq.trans (congrArg Finset.card ?_) (Family.plan_frequency j)
        ext p
        simp only [mem_filter]
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, freq] using hr

/-- After the header, the adaptive tree reads its selected page and sends
the whole b-bit page. It consumes exactly zero resident bits. -/
theorem hard_ad_zero (hd : 0 < D) (hle : l ≤ D) (K b : ℕ) :
    adBits (hard hd hle b) K b = 0 := by
  refine Nat.eq_zero_of_le_zero (ad_min ⟨⟨fun _ => 0, fun _ _ j => .read j .stop,
    fun _ _ m => m, ?_, ?_⟩⟩)
  · intro z i
    refine ⟨(hard hd hle b).header (z i), ?_⟩
    simp [run, hard, Family.want]
  · exact fun _ _ => rfl

/-- Convert all precommitted strategies, including arbitrary joint caches.
The local-read proof follows from equality of the actual masked page arrays. -/
def asCode (hd : 0 < D) (hle : l ≤ D) {C : Type}
    (p : Pre (hard hd hle b) K b C) :
    Joint.Code (Family.pages D l) (Family.want D l) (Word b) (Word b) C K where
  install := p.install
  plan := p.plan
  send c i j v := p.send c i j (mask (Family.pages D l (p.plan c i)) v)
  out := p.out
  localRead := by
    intro c i j x y agree
    apply congrArg (p.send c i j)
    funext a
    by_cases ha : a ∈ Family.pages D l (p.plan c i)
    · simp [mask, ha, agree a ha]
    · simp [mask, ha]
  ok := by
    intro z i
    rw [Family.want, sum_singleton]
    exact p.ok z i

/-- Remove the combinatorial page count from the two sides using the
exact incidence identity. No asymptotic estimate of a binomial coefficient. -/
theorem normalize (hd : 0 < D) (hl : 0 < l) (hle : l ≤ D) (q L R k : ℕ)
    (h : L * (D.choose l * q)^k ≤
      R * (D.choose l + (q-1)*(D-1).choose (l-1))^k) :
    L * (q * D)^k ≤ R * (D + (q-1)*l)^k := by
  have eq : (D.choose l + (q-1)*(D-1).choose (l-1)) * D =
      (D + (q-1)*l) * D.choose l := by
    rw [add_mul, add_mul]
    have he := Family.coefficient hd hl
    rw [mul_assoc, Nat.mul_comm ((D-1).choose (l-1)), he]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) (Nat.choose_pos hle))
  calc
    _ = L * (D.choose l * q)^k * D^k := by simp only [mul_pow]; ac_rfl
    _ ≤ R * (D.choose l + (q-1)*(D-1).choose (l-1))^k * D^k :=
      Nat.mul_le_mul_right _ h
    _ = _ := by rw [mul_assoc, ← mul_pow, eq, mul_pow, mul_assoc]

/-- Every split yields a simultaneous finite lower bound on this one task. -/
theorem hard_lower (hd : 0 < D) (hl : 0 < l) (hle : l ≤ D) (s k b : ℕ) :
    min (D-l+1) ((2^b)^s) * (2^b * D)^k ≤
      2^(gap (hard hd hle b) (s+k) b) * (D + (2^b - 1)*l)^k := by
  obtain ⟨p⟩ := pre_opt (hard hd hle b) (s+k) b
  have h := Family.converse hle s k (asCode hd hle p)
  rw [gap, hard_ad_zero, Nat.sub_zero]
  apply normalize hd hl hle
  simpa only [Word, Fintype.card_fin] using h

theorem lower (D l s : ℕ) (hd : 0 < D) (hl : 0 < l) (hle : l ≤ D)
    (hn : 2^D ≤ N) (hr : ρ * (D : ℝ) ≤ (l : ℝ)) (hs : s ≤ K) :
    min (D-l+1) ((2^b)^s) * (2^b * D)^(K-s) ≤
      2^(G N K b ρ) * (D + (2^b - 1)*l)^(K-s) := by
  have h := hard_lower hd hl hle s (K-s) b
  rw [Nat.add_sub_of_le hs] at h
  exact h.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (gap_le (hard_allowed hd hle b hn hr))))

end E83.Protocol

#print axioms E83.Protocol.bounded
#print axioms E83.Protocol.full
#print axioms E83.Protocol.gap_le
#print axioms E83.Protocol.attained
#print axioms E83.Protocol.upper
#print axioms E83.Protocol.hard_allowed
#print axioms E83.Protocol.hard_ad_zero
#print axioms E83.Protocol.normalize
#print axioms E83.Protocol.hard_lower
#print axioms E83.Protocol.lower
