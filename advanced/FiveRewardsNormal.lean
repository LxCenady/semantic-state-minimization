import FiveRewardsSpace

/-! A normalized rational potential, shared by all past depths. -/
namespace SSM.FiveRewards
open SSM.Certificates SSM.RationalKernel Suffix

def potential (p : Q) : Vec :=
  ![0, (last p.1).toNat / (2 : ℚ),
    (ten p.1).toNat / (2 : ℚ) + (last p.1).toNat / (4 : ℚ),
    (pending p.1).toNat / (3 : ℚ), p.2.toNat / (4 : ℚ)]

def common : Vec := ![1,1/2,1/4,1/3,1/2]

def onOne (p : Q) : Vec :=
  ![1, (last p.1).toNat / (2 : ℚ) + 1/2,
    (ten p.1).toNat / (2 : ℚ) - (last p.1).toNat / (4 : ℚ) + 1/4,
    (pending p.1).toNat / (3 : ℚ) + 1/3, p.2.toNat / (2 : ℚ) + 1/4]

theorem anchored : potential initial = 0 := by
  funext i
  fin_cases i <;> norm_num [potential,initial,last,ten,pending]

theorem corrected_one (p : Q) :
    corrected step w potential p true = onOne p := by
  funext i
  simp only [corrected,Pi.add_apply,Pi.sub_apply,w,asRat,reward]
  fin_cases i <;> norm_num [inc,potential,step,next_last,next_ten,
    next_pending,onOne,common] <;> try ring1
  all_goals first | (cases h : pending p.1 <;> norm_num [h] <;> done) |
    (cases h : p.2 <;> norm_num [h])

theorem corrected_zero (p : Q) :
    corrected step w potential p false = common - onOne p := by
  funext i
  simp only [corrected,Pi.add_apply,Pi.sub_apply,w,asRat,reward]
  fin_cases i <;> norm_num [inc,potential,step,next_last,next_ten,
    next_pending,onOne,common] <;> try ring1
  all_goals first | (cases h : pending p.1 <;> norm_num [h] <;> done) |
    (cases h : p.2 <;> norm_num [h])

theorem normal : Normal step w potential := by
  intro p q
  rw [Fintype.sum_bool,Fintype.sum_bool,corrected_one,corrected_zero,
    corrected_one,corrected_zero]
  abel

def V (j : ℕ) : Submodule ℚ Vec :=
  Submodule.span ℚ (Set.range (diff step j (corrected step w potential)))

theorem any_normal (z : Q → Vec) (h : Normal step w z) (j : ℕ) :
    Submodule.span ℚ (Set.range (diff step j (corrected step w z))) = V j :=
  (certificate_space step connected j w z h).trans
    (certificate_space step connected j w potential normal).symm

noncomputable def r (K : ℕ) := Module.finrank ℚ (V (K-1))

theorem common_end (p q : Q) (v : Word) :
    (1 ≤ v.length → last (v.foldl step p).1 = last (v.foldl step q).1) ∧
    (2 ≤ v.length → ten (v.foldl step p).1 = ten (v.foldl step q).1) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil]
    change (1 ≤ _ → last (advance _ a) = last (advance _ a)) ∧
      (2 ≤ _ → ten (advance _ a) = ten (advance _ a))
    simp only [next_last,next_ten]
    exact ⟨fun _ => trivial,fun h => by rw [ih.1 (by omega)]⟩

theorem block_end {j : ℕ} {p q : Q} (h : Past.Block step j p q) :
    (1 ≤ j → last p.1 = last q.1) ∧ (2 ≤ j → ten p.1 = ten q.1) := by
  induction h with
  | refl => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | flip _ ih => exact ⟨fun t => (ih.1 t).symm,fun t => (ih.2 t).symm⟩
  | join _ _ h g => exact ⟨fun t => (h.1 t).trans (g.1 t),fun t => (h.2 t).trans (g.2 t)⟩
  | word v h p q =>
    rw [← h]
    exact common_end p q v

theorem upper_V (j : ℕ) : V j ≤ tailSpace (min (j+1) 3) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨p,q⟩,h⟩,a⟩,rfl⟩ i hi
  obtain ⟨hl,ht⟩ := block_end h
  have one : onOne p i = onOne q i := by
    fin_cases i
    · rfl
    · simp [onOne,hl (by simp at hi; omega)]
    · simp [onOne,hl (by simp at hi; omega),ht (by simp at hi; omega)]
    · simp at hi
    · simp at hi
  change (corrected step w potential p a - corrected step w potential q a) i = 0
  cases a <;> simp only [corrected_one,corrected_zero,Pi.sub_apply,one,sub_self]

end SSM.FiveRewards
#print axioms SSM.FiveRewards.normal
#print axioms SSM.FiveRewards.any_normal
#print axioms SSM.FiveRewards.upper_V
