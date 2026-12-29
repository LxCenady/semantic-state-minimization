import TwoScaleGridBases

/-! Product packing with integer rounding and a uniform length constant.
No alphabet finiteness beyond the supplied fast and slow constructions
is needed here. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))


/-- Disjointness suffices because only differences, not absolute rewards,
are required to belong to the two direction spaces. -/
theorem block_product {P U : Submodule ℚ (Vec d)} {K n m a b : ℕ}
    (disj : Disjoint P U) (fast : Block M P K n a) (slow : Block M U K m b) :
    Block M (P ⊔ U) K (n+m) (a*b) := by
  obtain ⟨I,fi,x,ci,⟨xi,xm⟩,xin,xd⟩ := fast
  obtain ⟨J,fj,y,cj,⟨yi,ym⟩,yin,yd⟩ := slow
  refine ⟨I × J,inferInstance,fun i => (x i.1).join (y i.2),?_,⟨?_,?_⟩,?_,?_⟩
  · rw [Fintype.card_prod,ci,cj]
  · intro i
    rw [System.Loop.join_len]
    exact Nat.add_le_add (xi i.1) (yi i.2)
  · exact fun i j => (xm i.1 j.1).append (ym i.2 j.2)
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change val M M.o ((x i).join (y j)).word = val M M.o ((x k).join (y l)).word at eq
    rw [val_join,val_join] at eq
    have diff : val M M.o (x i).word - val M M.o (x k).word =
        val M M.o (y l).word - val M M.o (y j).word := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (val M M.o (y l).word)]
      exact eq
    have zero := Submodule.disjoint_def.mp disj _ (xd i k) (diff.symm ▸ yd l j)
    exact Prod.ext (xin (sub_eq_zero.mp zero)) (yin (sub_eq_zero.mp (diff.symm.trans zero)).symm)
  · intro i j
    rw [val_join,val_join,add_sub_add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (xd i.1 j.1))
      (Submodule.mem_sup_right (yd i.2 j.2))

theorem grid_length {F S B K N : ℕ} (hf : 3*F ≤ B) (hs : 3*S ≤ B)
    (ok : F = 0 ∨ B*K ≤ N) :
    F*(K+N/B) + S*(K*(N/K/B)) ≤ N := by
  have paid : 3*(F*K) ≤ N := by
    rcases ok with rfl|h
    · simp
    · rw [← mul_assoc]
      exact (Nat.mul_le_mul_right K hf).trans h
  have fast : 3*(F*(N/B)) ≤ N := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hf).trans (Nat.mul_div_le N B)
  have slow : 3*(S*(K*(N/K/B))) ≤ N := by
    rw [← mul_assoc,mul_left_comm]
    exact (Nat.mul_le_mul_left K ((Nat.mul_le_mul_right _ hs).trans
      (Nat.mul_div_le (N/K) B))).trans (Nat.mul_div_le N K)
  rw [mul_add]
  omega

theorem grid_volume (a b N K : ℕ) {B : ℕ} (pos : 0 < B) :
    scale a b N K ≤ B^(a+b) * ((N/B+1)^a * (N/K/B+1)^b) := by
  have up (n : ℕ) : 1+n ≤ B*(n/B+1) := by
    rw [add_comm]
    exact Nat.lt_mul_div_succ n pos
  calc
    _ ≤ (B*(N/B+1))^a * (B*(N/K/B+1))^b :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (up _) _) (Nat.pow_le_pow_left (up _) _)
    _ = _ := by rw [pow_add,mul_pow,mul_pow,mul_mul_mul_comm]

/-- Uniform over all lengths with one common-past relation. -/
theorem grids_at (z : Q → Vec d) (j : ℕ) (slow : ∀ v ∈ V M z j, Slow M j v) :
    ∃ C : ℕ, 0 < C ∧ ∀ (K N : ℕ), 0 < K → SamePast M j = SamePast M (K-1) →
      (h M = 0 ∨ C*K ≤ N) → Grid M K N (h M) (r M z K - h M) C := by
  obtain ⟨F,zero,fast⟩ := fast_blocks M
  obtain ⟨U,le,disj,dim⟩ := lift_space M z j
  obtain ⟨S,pairs⟩ := slow_blocks M j U fun v hv => slow v (le hv)
  let B := 3*F + 3*S + 1
  let b := Module.finrank ℚ U
  let C := B + B^(h M + b)
  have pos : 0 < B := Nat.succ_pos _
  have bc : B ≤ C := Nat.le_add_right _ _
  refine ⟨C,pos.trans_le bc,?_⟩
  intro K N hk rel hlen
  have cost := grid_length (K:=K) (N:=N) (F:=F) (S:=S) (B:=B)
    (by unfold B; omega) (by unfold B; omega)
    (hlen.imp zero ((Nat.mul_le_mul_right K bc).trans ·))
  have slowPack : Block M U K (S*(K*(N/K/B))) ((N/K/B+1)^b) := by
    have e := pairs (K-1) (N/K/B) rel
    rw [Nat.sub_add_cancel hk] at e
    exact e
  obtain ⟨I,f,x,card,⟨len,agree⟩,inj,_⟩ :=
    block_product M disj (fast K (N/B) hk) slowPack
  have rhs : r M z K - h M = b := by
    rw [r,← V_congr M z rel,← dim]
  rw [rhs]
  refine ⟨I,f,x,⟨fun i => (len i).trans cost,agree⟩,inj,?_⟩
  rw [card]
  exact (grid_volume _ _ _ _ pos).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- Simultaneous packing at every order. The constant is a maximum over
a finite range of binary relations, with no dependence on N or K. -/
theorem grids [Fintype Q] (z : Q → Vec d)
    (slow : ∀ j, ∀ v ∈ V M z j, Slow M j v) :
    ∃ C : ℕ, 0 < C ∧ ∀ (K N : ℕ), 0 < K → (h M = 0 ∨ C*K ≤ N) →
      Grid M K N (h M) (r M z K - h M) C := by
  let J := Set.range (SamePast M)
  let rep (i : J) : ℕ := i.prop.choose
  choose C _pos spec using fun i : J => grids_at M z (rep i) (slow _)
  let bound := Finset.univ.sup C + 1
  refine ⟨bound,Nat.succ_pos _,?_⟩
  intro K N hk ok
  let i : J := ⟨SamePast M (K-1),K-1,rfl⟩
  have small : C i ≤ bound := Nat.le_succ_of_le (Finset.le_sup (f:=C) (Finset.mem_univ i))
  have eq : SamePast M (rep i) = SamePast M (K-1) := i.prop.choose_spec
  obtain ⟨I,f,x,pack,inj,vol⟩ := spec i K N hk eq
    (ok.imp_right ((Nat.mul_le_mul_right K small).trans ·))
  exact ⟨I,f,x,pack,inj,vol.trans (Nat.mul_le_mul_right _ small)⟩

end
end SSM.TwoScale

#print axioms SSM.TwoScale.grids
