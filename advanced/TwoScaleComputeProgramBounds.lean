import TwoScaleComputeProgram

/-! Size control on the executable program itself. These estimates allow
the supplied enumeration order and the extra zero rows. -/
namespace SSM.TwoScale.Compute.Program
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (U : Enum I) (V : Enum J)

theorem stored_length (X : Matrix I J ℚ) (n : ℕ) :
    (iterate U V X n).2.rows.length = (U.prod V).items.length := by
  induction n with
  | zero => simp [iterate,store,table]
  | succ n ih =>
    rw [iterate]
    split
    · exact ih
    · simp [store,table]

def Bounded (rows cols w : ℕ) (X : Matrix I J ℚ) : Prop :=
  V.items.length ≤ cols ∧ (U.prod V).items.length ≤ rows * cols ∧
  ∀ n, (iterate U V X n).2.rows.length ≤ rows * cols ∧
    ∀ i j, let x := view (iterate U V X n).2 i j
           let cap := 2 ^ ((cols+1+w)*(cols+1))
           x.num.natAbs ≤ cap ∧ x.den ≤ cap

theorem bounded {rows cols w : ℕ} (X : Matrix I J ℚ)
    (height : Fintype.card I ≤ rows) (width : Fintype.card J ≤ cols)
    (entry : ∀ i j, Small (2^w) (X i j)) : Bounded U V rows cols w X := by
  have len : (U.prod V).items.length ≤ rows * cols := by
    rw [Enum.size,Fintype.card_prod]
    exact Nat.mul_le_mul height width
  refine ⟨V.size.le.trans width,len,fun n =>
    ⟨(stored_length U V X n).le.trans len,?_⟩⟩
  intro i j
  obtain ⟨D,hD⟩ := rounds_bound _ (U.prod V).full entry n
  have rk := (rounds_rank _ (U.prod V).full X n).1
  rw [← iterate_spec] at hD rk
  dsimp only at hD rk
  obtain ⟨ne,den,num⟩ := quotient_bound hD i j
  have le := X.rank_le_card_width.trans width
  have cap (m : ℕ) (hm : m ≤ cols+1) :
      cost (2^w) m ≤ 2 ^ ((cols+1+w)*(cols+1)) :=
    (cost_bits le_rfl _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.add_le_add_right hm w) hm))
  exact reduced ne (den.mono (cap _ (by omega))) (num.mono (cap _ (by omega)))

variable [Fintype Q] [Fintype A] (S : Enum Q) (L : Enum A)
  [DecidableEq Q] [DecidableEq A] (M : System Q A (Fin d))

omit [Fintype J] [DecidableEq J] [DecidableEq A] in
theorem mask_small {W n : ℕ} (f : (Q × Q) × A → J → ℚ) (X : Matrix (Edge M.step n) J ℚ)
    (e : ∀ a : Edge M.step n, f (a.1.val,a.2) = X.row a)
    (small : ∀ i j, Small W (X i j)) :
    ∀ i j, Small W (mask S L M.step n f i j) := by
  rintro ⟨x,a⟩ j
  by_cases h : Past.Block M.step n x.1 x.2
  · have eq := (blocks_iff S L M.step n x.1 x.2).mpr h
    change Small W ((if blocks S L M.step n x then f (x,a) else 0) j)
    rw [if_pos eq]
    exact (congrFun (e (⟨x,h⟩,a)) j).symm ▸ small _ _
  · have eq := mt (blocks_iff S L M.step n x.1 x.2).mp h
    change Small W ((if blocks S L M.step n x then f (x,a) else 0) j)
    rw [if_neg eq]
    exact ⟨0,by simp,by simp⟩

theorem fast_small {W : ℕ} (h : WeightBound M W) :
    ∀ e i, Small (4 * Fintype.card Q ^ 2 * W) (fast S L M.step M.weight e i) := by
  rintro ⟨p,a⟩ i
  let R := plan (S.prod S) L (graph M)
  by_cases h' : Reach (graph M) (graph M p a) p
  · have e := (access_iff (S.prod S) L (pairStep M.step) (pairStep M.step p a) p).mpr h'
    simp only [fast,fastTable,table_eq,Matrix.of_apply,e,if_true]
    exact fast_entry M R h ⟨(p,a),h'⟩ i
  · have e := mt (access_iff (S.prod S) L (pairStep M.step) (pairStep M.step p a) p).mp h'
    simp only [fast,fastTable,table_eq,Matrix.of_apply,if_neg e]
    exact ⟨0,by simp,by simp⟩

theorem program_sizes (K b : ℕ) (h : WeightBound M (2^b)) :
    let n := min (K-1) (S.items.length-1)
    let E := (S.prod S).prod L
    let rows := Fintype.card Q ^ 2 * Fintype.card A
    let cols := Fintype.card Q + d
    let w := 2 + Fintype.card Q ^ 2 + b
    Bounded E (numbers d) rows cols w (fast S L M.step M.weight) ∧
    Bounded E S rows cols w (mask S L M.step n (edgeB M.step)) ∧
    Bounded E (S.sum (numbers d)) rows cols w (mask S L M.step n (edgeBY M.step M.weight)) := by
  let q := Fintype.card Q
  let n := min (K-1) (S.items.length-1)
  have cap : 4 * q^2 * 2^b ≤ 2^(2+q^2+b) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le)
  have bcap : max 2 (2*2^b) ≤ 2^(2+q^2+b) := by
    rw [pow_add]
    have two : 2 ≤ 2^(2+q^2) := Nat.le_self_pow (by omega) _
    exact max_le (two.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      (Nat.mul_le_mul_right _ two)
  have height : Fintype.card ((Q × Q) × A) ≤ q^2 * Fintype.card A := by simp [q,sq]
  refine ⟨bounded _ _ _ height (by simp) (fun e i => (fast_small S L M h e i).mono cap),
    bounded _ _ _ height (Nat.le_add_right _ _) (mask_small S L M _ _ (edgeB_eq M n)
      (fun e i => (B_entry M n e i).mono ((le_max_left _ _).trans bcap))),
    bounded _ _ _ height (by simp) (mask_small S L M _ _ (edgeBY_eq M n)
      (fun e i => (BY_entry M h n e i).mono bcap))⟩

end SSM.TwoScale.Compute.Program

#print axioms SSM.TwoScale.Compute.Program.program_sizes
