import ExposedScale

/-! Compose the two-scale profile bounds with an online decision
reduction and its matching-loop tests. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.TwoScale
variable {Q A J E Y : Type} [Fintype E] (d : System Q A J)
    (P : (J → ℤ) →+ (E → ℤ)) (legal : (J → ℤ) → Y → Prop) (z : Q → Vec (Fintype.card E))

def rate (K N : ℕ) :=
  realScale (h (d.project P)) (r (d.project P) z K - h (d.project P)) N K

def Upper :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K N : ℕ), 0 < K →
    ∃ (S : Type) (_ : Fintype S) (c : Machine A S), Blind c ∧ d.Solves K N c legal ∧
      (Fintype.card S:ℝ) ≤ C * d.rate P z K N

def Lower :=
  ∃ (W : ℕ) (D : ℝ), 0 < W ∧ 0 < D ∧ ∀ (K N : ℕ), 0 < K →
    (h (d.project P) = 0 ∨ W*K ≤ N) →
    ∀ (S : Type) [Fintype S] (c : Machine A S), d.Solves K N c legal →
      d.rate P z K N ≤ D * Fintype.card S

def Tests :=
  ∃ C : ℕ, ∀ (I S : Type) [Fintype I] [Fintype S] (n K N : ℕ) (x : I → d.Loop),
    d.Packed K n x → Function.Injective (fun i => P (x i).val) →
    2*n+(1+n+n)*C ≤ N → ∀ c : Machine A S, d.Solves K N c legal →
    Fintype.card I ≤ Fintype.card S

variable [Fintype Q] [Fintype A] [Fintype J] [Nonempty J] {L : Finset J}

theorem projected_upper (reps : d.Reps L)
    (lift : ∀ {K N : ℕ} {S : Type} {c : Machine A S}, d.Outputs K N c P →
      d.Solves K N (d.augment reps c) legal) : d.Upper P legal z := by
  obtain ⟨C,codes⟩ := upper (d.project P) z
  let B := Fintype.card (d.Control reps)
  refine ⟨↑(C*B+1),by positivity,?_⟩
  intro K N hk
  obtain ⟨S,fs,c,blind,ok,bound⟩ := codes K N hk
  refine ⟨S × d.Control reps,inferInstance,d.augment reps c,
    d.preserve_blind reps c blind,lift (d.project_outputs P ok),?_⟩
  let a := h (d.project P)
  let b := r (d.project P) z K - a
  have cost : Fintype.card (S × d.Control reps) ≤ (C*B+1)*scale a b N K := by
    rw [d.control_factor reps]
    exact (Nat.mul_le_mul_right B bound).trans (by
      rw [mul_right_comm C]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply le_trans (b:=(↑(C*B+1):ℝ) * (scale a b N K:ℝ))
  · exact_mod_cast cost
  · exact mul_le_mul_of_nonneg_left (scale_le_real _ _ _ _ hk) (by positivity)

omit [Fintype A] [Fintype J] [Nonempty J] in
theorem projected_lower (tests : d.Tests P legal)
    (slow : ∀ j, ∀ v ∈ V (d.project P) z j, Slow (d.project P) j v) :
    d.Lower P legal z := by
  obtain ⟨C,test⟩ := tests
  obtain ⟨B,pos,pack⟩ := grids (d.project P) z slow
  have op := overhead_pos C
  let D := ((2:ℝ)*overhead C)^Fintype.card E
  refine ⟨B*overhead C,D*B,by positivity,by unfold D; positivity,?_⟩
  intro K N hk where_ok S fs c ok
  let n := N / overhead C
  let a := h (d.project P)
  let b := r (d.project P) z K - a
  have en : a = 0 ∨ B*K ≤ n := where_ok.imp_right fun fit =>
    (Nat.le_div_iff_mul_le op).mpr (by rwa [mul_right_comm])
  have capacity : scale a b n K ≤ B * Fintype.card S := by
    by_cases np : 0 < n
    · obtain ⟨I,fi,x,good,inj,size⟩ := d.project_grid P (pack K n hk en)
      exact size.trans (Nat.mul_le_mul_left _ (test I S n K N x good inj
        (reserve np (Nat.div_mul_le_self _ _)) c ok))
    · have ne : Nonempty S := ⟨c.initial⟩
      rw [scale,Nat.eq_zero_of_not_pos np]
      simpa using (show 1 ≤ B * Fintype.card S from Nat.mul_pos pos Fintype.card_pos)
  rw [mul_assoc]
  refine (real_shrink (d.project P) z N hk C).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast capacity) (by positivity)

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.projected_upper
#print axioms SSM.Exposed.System.projected_lower
