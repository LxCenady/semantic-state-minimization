import Growth

/-! The unrestricted optimum for the partial-table task. The profile itself
admits an online transition. Count its values by separating supports. -/
namespace SSM.Adaptive
noncomputable section
open scoped Classical BigOperators
open SSM.Growth SSM.StreamingBridge SSM.FixedMatrix SSM.RationalKernel
variable {m n : ℕ}

def active (P : Table m n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∀ j ∈ S, (P i j).isSome)

def block (P : Table m n) (S : Finset (Fin n)) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => if i ∈ active P S ∧ j ∈ S then row P i j else 0

def q (P : Table m n) : ℕ := Finset.univ.sup fun S => (block P S).rank

def rectangle (P : Table m n) (I : Finset (Fin m)) (S : Finset (Fin n)) :
    Matrix I S ℚ := fun i j => row P i.val j.val

theorem rectangle_le (P : Table m n) (I : Finset (Fin m)) (S : Finset (Fin n))
    (full : ∀ i ∈ I, ∀ j ∈ S, (P i j).isSome) :
    (rectangle P I S).rank ≤ q P := by
  have eq : rectangle P I S = (block P S).submatrix (fun i : I => i.val) (fun j : S => j.val) := by
    ext i j
    have hi : i.val ∈ active P S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,full _ i.property⟩
    simp [Matrix.submatrix,rectangle,block,hi,j.property]
  rw [eq]
  refine le_trans ?_ (Finset.le_sup (f:=fun T => (block P T).rank) (Finset.mem_univ S))
  change _ ≤ (block P S).rank
  rw [← Matrix.cRank_toNat_eq_rank,← Matrix.cRank_toNat_eq_rank]
  exact Cardinal.toNat_le_toNat (Matrix.cRank_submatrix_le _ _ _)
    (lt_of_le_of_lt (Matrix.cRank_le_card_width _) (Cardinal.nat_lt_aleph0 _))

theorem pad_rank (P : Table m n) (S : Finset (Fin n)) :
    (block P S).rank ≤ (rectangle P (active P S) S).rank := by
  let I := active P S
  let L : Matrix (Fin m) I ℚ := fun i a => if i = a.val then 1 else 0
  let R : Matrix S (Fin n) ℚ := fun b j => if b.val = j then 1 else 0
  let M := rectangle P I S
  have eq : block P S = L * M * R := by
    ext i j
    by_cases hj : j ∈ S
    · rw [Matrix.mul_apply,Finset.sum_eq_single (⟨j,hj⟩ : S)]
      · simp only [R,↓reduceIte,mul_one,Matrix.mul_apply]
        by_cases hi : i ∈ I
        · rw [Finset.sum_eq_single (⟨i,hi⟩ : I)]
          · simp [block,show i ∈ active P S from hi,hj,L,M,rectangle]
          · intro a _ h
            simp [L,show i ≠ a.val from fun e => h (Subtype.ext e.symm)]
          · simp
        · rw [Finset.sum_eq_zero]
          · simp [block,show i ∉ active P S from hi]
          · intro a _
            simp [L,show i ≠ a.val from fun e => hi (e.symm ▸ a.property)]
      · intro b _ h
        simp [R,show b.val ≠ j from fun e => h (Subtype.ext e)]
      · simp
    · rw [Matrix.mul_apply,Finset.sum_eq_zero]
      · simp [block,hj]
      · intro b _
        simp [R,show b.val ≠ j from fun e => hj (e ▸ b.property)]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The exponent really is attained by a fully specified submatrix. -/
theorem q_attained (P : Table m n) :
    ∃ I S, (∀ i ∈ I, ∀ j ∈ S, (P i j).isSome) ∧ (rectangle P I S).rank = q P := by
  obtain ⟨S,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun S => (block P S).rank)
  have full : ∀ i ∈ active P S, ∀ j ∈ S, (P i j).isSome :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  exact ⟨active P S,S,full,le_antisymm (rectangle_le _ _ _ full)
    (le_trans (le_of_eq e) (pad_rank P S))⟩

def profile (P : Table m n) (w : List (Fin n)) (i : Fin m) := answer P i (counts w)

def step (P : Table m n) (z : Fin m → Option ℚ) (a : Fin n) (i : Fin m) :=
  (z i).bind fun s => (P i a).map fun x => s+x

theorem feasible_iff (P : Table m n) (w : List (Fin n)) (i : Fin m) :
    feasible P i (counts w) ↔ i ∈ active P w.toFinset := by
  simp [feasible,counts,active,List.count_eq_zero]

theorem profile_step (P : Table m n) (w : List (Fin n)) (a : Fin n) :
    profile P (w++[a]) = step P (profile P w) a := by
  funext i
  have hi : feasible P i (counts (w++[a])) ↔ feasible P i (counts w) ∧ (P i a).isSome := by
    simp [feasible_iff,active,or_imp,forall_and,and_comm]
  have add := counter_update (row P : Matrix (Fin m) (Fin n) ℚ) w a i
  simp only [step,profile,answer,hi,add]
  by_cases h : feasible P i (counts w) <;> cases e : P i a <;> simp [h,e,row]

theorem online (P : Table m n) (w : List (Fin n)) :
    w.foldl (step P) (profile P []) = profile P w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [List.foldl_append, ih, profile_step]; rfl

def keep (S : Finset (Fin n)) (w : List (Fin n)) := w.filter fun j => decide (j ∈ S)

theorem block_value (P : Table m n) (S : Finset (Fin n)) (w : List (Fin n)) (i : Fin m) :
    totals (block P S) w i =
      if i ∈ active P S then (profile P (keep S w) i).getD 0 else 0 := by
  by_cases hi : i ∈ active P S
  · have ok : feasible P i (counts (keep S w)) := by
      rw [feasible_iff]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro j hj
      exact (Finset.mem_filter.mp hi).2 j (of_decide_eq_true
        (List.mem_filter.mp (List.mem_toFinset.mp hj)).2)
    simp only [if_pos hi,profile,answer,if_pos ok,Option.getD_some]
    change (∑ j, block P S i j * (counts w j : ℚ)) =
      (∑ j, row P i j * (counts (keep S w) j : ℚ))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · have h : (fun k => decide (k ∈ S)) j = true := decide_eq_true hj
      simp only [block,if_pos (And.intro hi hj),counts,keep,List.count_filter (l:=w) (a:=j) (p:=fun k => decide (k ∈ S)) h]
    · have h : j ∉ keep S w := by simp [keep,hj]
      simp [block,hj,counts,List.count_eq_zero_of_not_mem h]
  · simp [totals,form,block,hi]

theorem adaptive_lower (P : Table m n) (N : ℕ) :
    (N+1)^q P ≤ (q P+1)^q P * reached (profile P) N := by
  obtain ⟨S,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun S => (block P S).rank)
  let d (z : Fin m → Option ℚ) (i : Fin m) := if i ∈ active P S then (z i).getD 0 else 0
  have le : reached (totals (block P S)) N ≤ reached (profile P) N := by
    apply Finset.card_le_card_of_surjOn d
    rintro _ hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have ok := (mem_words (keep S w) N).mpr
      ((List.length_filter_le _ w).trans ((mem_words w N).mp hw))
    exact ⟨profile P (keep S w),Finset.mem_image.mpr ⟨_,ok,rfl⟩,
      funext fun i => (block_value P S w i).symm⟩
  unfold q
  rw [e]
  exact (vector_lower _ N).trans (Nat.mul_le_mul_left _ le)

def restore (P : Table m n) (S : Finset (Fin n)) (v : Fin m → ℚ) (i : Fin m) :=
  if i ∈ active P S then some (v i) else none

theorem restore_profile (P : Table m n) (w : List (Fin n)) :
    restore P w.toFinset (totals (block P w.toFinset) w) = profile P w := by
  have hw : keep w.toFinset w = w := List.filter_eq_self.mpr
    (fun _ h => decide_eq_true (List.mem_toFinset.mpr h))
  funext i
  simp only [restore,block_value,hw,profile,answer,feasible_iff]
  split <;> rfl

theorem adaptive_upper (P : Table m n) :
    ∃ C : ℕ, ∀ N, reached (profile P) N ≤ C*(N+1)^q P := by
  choose B hB using fun S => vector_upper (block P S)
  refine ⟨∑ S, B S,?_⟩
  intro N
  let parts (S : Finset (Fin n)) :=
    ((words n N).image (totals (block P S))).image (restore P S)
  have sub : (words n N).image (profile P) ⊆ Finset.univ.biUnion parts := by
    intro _ hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_biUnion.mpr ⟨w.toFinset,Finset.mem_univ _,?_⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨w,hw,rfl⟩,restore_profile P w⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S hS
  have hq : (block P S).rank ≤ q P :=
    Finset.le_sup (f:=fun T => (block P T).rank) hS
  exact Finset.card_image_le.trans ((hB S N).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos N) hq)))

/-- For *each* horizon, even a different implementation chosen for that
horizon must distinguish all profiles. The fold above attains equality. -/
theorem optimal (P : Table m n) (N : ℕ) {β : Type} [DecidableEq β]
    (init : β) (update : β → Fin n → β) (read : β → Fin m → Option ℚ)
    (ok : ∀ w : List (Fin n), w.length ≤ N → ∀ i,
      read (w.foldl update init) i = answer P i (counts w)) :
    reached (fun w => w.foldl (step P) (profile P [])) N = reached (profile P) N ∧
    reached (profile P) N ≤ reached (fun w => w.foldl update init) N := by
  exact ⟨by simp only [online],decoded_le N read (fun w hw => funext (ok w hw))⟩

theorem unrestricted_growth (P : Table m n) :
    ∃ C : ℕ, ∀ N, (N+1)^q P ≤ (q P+1)^q P * reached (profile P) N ∧
      reached (profile P) N ≤ C*(N+1)^q P := by
  obtain ⟨C,h⟩ := adaptive_upper P
  exact ⟨C,fun N => ⟨adaptive_lower P N,h N⟩⟩

end
end SSM.Adaptive
#print axioms SSM.Adaptive.q_attained
#print axioms SSM.Adaptive.optimal
#print axioms SSM.Adaptive.unrestricted_growth
