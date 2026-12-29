import TwoScaleFamilies

/-! Single-scale products of independent loop families. The choices made by
different coordinates use a common concatenation order. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))


theorem val_join (x y : M.Loop) :
    val M M.o (x.join y).word = val M M.o x.word + val M M.o y.word := by
  change val M M.o (x.word ++ y.word) = _
  rw [val_append,x.closed]

/-- Move copies from the right alternative to the left one, including
the empty split when the length budget buys zero copies. -/
theorem split_pair {K L : ℕ} (x y : M.Loop) (len : x.word.length ≤ L)
    (agree : Match K x.word y.word) (m : ℕ) :
    ∃ w : Fin (m+1) → M.Loop, M.Packed K (L*m) w ∧
      ∀ i, val M M.o (w i).word = val M M.o (w 0).word +
        (i.val:ℚ) • (val M M.o x.word - val M M.o y.word) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ⟨[],rfl⟩,⟨fun _ => Nat.zero_le _,fun _ _ => Match.refl _⟩,?_⟩
    intro i
    rw [show i = 0 from Fin.ext (by simp)]
    simp
  | succ m ih =>
    obtain ⟨w,⟨hs,hm⟩,hv⟩ := ih
    let u : Fin (m+1+1) → M.Loop :=
      Fin.cases (y.join (w 0)) (fun i => x.join (w i))
    have toZero (i) : Match K (u i).word (u 0).word := by
      cases i using Fin.cases with
      | zero => exact Match.refl _
      | succ i => exact agree.append (hm i 0)
    refine ⟨u,⟨?_,fun i j => (toZero i).trans (toZero j).symm⟩,?_⟩
    · intro i
      rw [Nat.mul_succ,add_comm]
      cases i using Fin.cases with
      | zero =>
        change (y.join (w 0)).word.length ≤ _
        rw [System.Loop.join_len,← agree.1.1]
        exact Nat.add_le_add len (hs 0)
      | succ i =>
        change (x.join (w i)).word.length ≤ _
        rw [System.Loop.join_len]
        exact Nat.add_le_add len (hs i)
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        change val M M.o (x.join (w i)).word = val M M.o (y.join (w 0)).word + _
        rw [val_join,val_join,hv i,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
        abel

variable {I : Type} {K m L : ℕ}

/-- The product through a subset of coordinates, keeping the signed
difference formula for proving injectivity and subspace membership. -/
theorem loop_product (C : I → ℕ) (u : I → Fin (m+1) → M.Loop)
    (hu : ∀ i, M.Packed K (C i * L) (u i)) (s : Finset I) :
    ∃ w : (I → Fin (m+1)) → M.Loop, M.Packed K ((∑ i ∈ s, C i)*L) w ∧
      ∀ a b, val M M.o (w a).word - val M M.o (w b).word =
        ∑ i ∈ s, (val M M.o (u i (a i)).word - val M M.o (u i (b i)).word) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨[],rfl⟩,⟨fun _ => Nat.zero_le _,fun _ _ => Match.refl _⟩,
      fun _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w,⟨le,eq⟩,diff⟩ := ih
    refine ⟨fun a => (u i (a i)).join (w a),⟨?_,?_⟩,?_⟩
    · intro a
      rw [System.Loop.join_len,Finset.sum_insert hi,add_mul]
      exact Nat.add_le_add ((hu i).1 (a i)) (le a)
    · intro a b
      exact ((hu i).2 _ _).append (eq a b)
    · intro a b
      rw [val_join,val_join,Finset.sum_insert hi,← diff a b]
      abel

def Block (H : Submodule ℚ (Vec d)) (K n size : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → M.Loop), Fintype.card I = size ∧
    M.Packed K n x ∧ Function.Injective (fun i => val M M.o (x i).word) ∧
    ∀ i j, val M M.o (x i).word - val M M.o (x j).word ∈ H

theorem independent_block [Fintype I] (H : Submodule ℚ (Vec d)) (v : I → Vec d)
    (ind : LinearIndependent ℚ v) (inside : ∀ i, v i ∈ H)
    (C : I → ℕ) (u : I → Fin (m+1) → M.Loop)
    (hu : ∀ i, M.Packed K (C i * L) (u i))
    (step : ∀ i j, val M M.o (u i j).word =
      val M M.o (u i 0).word + (j.val:ℚ) • v i) :
    Block M H K ((∑ i, C i)*L) ((m+1)^Fintype.card I) := by
  obtain ⟨w,pack,diff⟩ := loop_product M C u hu Finset.univ
  have changeVal (a b : I → Fin (m+1)) :
      val M M.o (w a).word - val M M.o (w b).word =
        ∑ i, ((a i).val - ((b i).val:ℚ)) • v i := by
    rw [diff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step i (a i),step i (b i),sub_smul,add_sub_add_left_eq_sub]
  refine ⟨_,inferInstance,w,by simp [Fintype.card_fun],pack,?_,?_⟩
  · intro a b he
    have z := (changeVal a b).symm.trans (sub_eq_zero.mpr he)
    funext i
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp ind) _ z i)
  · intro a b
    rw [changeVal]
    exact H.sum_mem fun i _ => H.smul_mem _ (inside i)

end
end SSM.TwoScale

#print axioms SSM.TwoScale.split_pair
#print axioms SSM.TwoScale.independent_block
