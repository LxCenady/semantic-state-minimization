import TwoScaleComputeRanks

/-! Explicit entry bounds for the three exact rational rank inputs.
Each bounded rational is proved to be an integer. -/
namespace SSM.TwoScale.Compute
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


def Small (W : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z:ℚ) = x ∧ z.natAbs ≤ W

namespace Small
variable {W V : ℕ} {x y : ℚ}

theorem mono (hx : Small W x) (h : W ≤ V) : Small V x :=
  hx.imp fun _ e => ⟨e.1,e.2.trans h⟩

theorem add (hx : Small W x) (hy : Small V y) : Small (W+V) (x+y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a+b,Int.cast_add _ _,(Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb)⟩

theorem sub (hx : Small W x) (hy : Small V y) : Small (W+V) (x-y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a-b,Int.cast_sub _ _,(Int.natAbs_sub_le _ _).trans (Nat.add_le_add ha hb)⟩

theorem mul (hx : Small W x) (hy : Small V y) : Small (W*V) (x*y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a*b,Int.cast_mul _ _,by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb⟩

theorem sum {I : Type} (s : Finset I) (f : I → ℚ) (h : ∀ i, Small W (f i)) :
    Small (s.card*W) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Finset.sum_insert hi,Nat.succ_mul,add_comm]
    exact (h i).add ih

theorem prod {I : Type} (s : Finset I) (f : I → ℚ) (h : ∀ i, Small W (f i)) :
    Small (W^s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Finset.prod_insert hi,pow_succ']
    exact (h i).mul ih

end Small

variable (M : System Q A (Fin d))

def WeightBound (W : ℕ) := ∀ p a i, (M.weight p a i).natAbs ≤ W

theorem path_entry {W : ℕ} (h : WeightBound M W) (p : Q) (w : List A) (i : Fin d) :
    Small (w.length*W) (val M p w i) := by
  induction w generalizing p with
  | nil => exact ⟨0,by simp [val,path],by simp⟩
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Small.add (show Small W (pay M p a i) from ⟨_,rfl,h p a i⟩) (ih (M.step p a))

theorem B_entry (j : ℕ) (e : Edge M.step j) (p : Q) :
    Small 2 (B M j e p) := by
  have delta (t u : Q) : Small 1 ((Pi.single t 1 - Pi.single u 1 : Q → ℚ) p) := by
    simp only [Pi.sub_apply,Pi.single_apply]
    split_ifs
    · exact ⟨0,by norm_num,by decide⟩
    · exact ⟨1,by norm_num,by decide⟩
    · exact ⟨-1,by norm_num,by decide⟩
    · exact ⟨0,by norm_num,by decide⟩
  exact (delta _ _).sub (delta _ _)

theorem BY_entry {W : ℕ} (h : WeightBound M W) (j : ℕ) (e : Edge M.step j) (i : Q ⊕ Fin d) :
    Small (max 2 (2*W)) (BY M j e i) := by
  cases i with
  | inl p => exact (B_entry M j e p).mono (le_max_left _ _)
  | inr i =>
    have wt (p) : Small W (pay M p e.2 i) := ⟨_,rfl,h p e.2 i⟩
    exact ((wt e.1.val.1).sub (wt e.1.val.2)).mono (by omega)

variable [Fintype Q] (R : Routes (graph M))

theorem fast_entry {W : ℕ} (h : WeightBound M W) (e : Internal M) (i : Fin d) :
    Small (4 * Fintype.card Q ^ 2 * W) (fastMatrix M R e i) := by
  let q := Fintype.card Q ^ 2
  have pathBound (p) : Small ((q-1)*W + (q-1)*W) (potential M R p i) := by
    have short : (R.route p).length < q := by simpa [q,sq] using R.short p
    have f x := (path_entry M h x (R.route p) i).mono
      (Nat.mul_le_mul_right W (Nat.le_sub_one_of_lt short))
    exact (f _).sub (f _)
  have wt (p) : Small W (pay M p e.val.2 i) := ⟨_,rfl,h p e.val.2 i⟩
  have one : Small (W+W) (reward M e.val.1 [e.val.2] i) := by
    simpa only [reward,val,path,add_zero,Pi.sub_apply,pay] using
      (wt e.val.1.1).sub (wt e.val.1.2)
  apply (((pathBound e.val.1).add one).sub (pathBound (graph M e.val.1 e.val.2))).mono
  have pos : 0 < q := by
    have := R.short e.val.1
    simpa [q,sq] using Nat.zero_lt_of_lt this
  change _ ≤ 4*q*W
  rw [Nat.sub_mul,one_mul]
  have hq : W ≤ q*W := Nat.le_mul_of_pos_left W pos
  rw [mul_assoc]
  omega

end
end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.fast_entry
#print axioms SSM.TwoScale.Compute.BY_entry
