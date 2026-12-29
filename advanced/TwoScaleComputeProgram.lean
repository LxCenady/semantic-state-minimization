import TwoScaleComputeProgramRoutes

/-! Fully finite evaluator. Its arguments are enumerations, the original
transition and reward functions, and the binary order. -/
namespace SSM.TwoScale.Compute.Program
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


variable {I J : Type} [Fintype I] [Fintype J]

def Enum.sum (U : Enum I) (V : Enum J) : Enum (I ⊕ J) where
  items := U.items.map Sum.inl ++ V.items.map Sum.inr
  full i := by cases i <;> simp [U.full,V.full]
  size := by simp [U.size,V.size]

def numbers (n : ℕ) : Enum (Fin n) :=
  ⟨List.finRange n,List.mem_finRange,by simp⟩

variable [DecidableEq I] [DecidableEq J] (U : Enum I) (V : Enum J)

def store (X : Matrix I J ℚ) := table (U.prod V) 0 (fun e => X e.1 e.2)

def view (C : Cache (I × J) ℚ) : Matrix I J ℚ := Matrix.of fun i j => C (i,j)

theorem view_store (X : Matrix I J ℚ) : view (store U V X) = X := by
  rw [view,store,table_eq]
  rfl

def iterate (X : Matrix I J ℚ) : ℕ → ℕ × Cache (I × J) ℚ
  | 0 => (0,store U V X)
  | n+1 =>
    let t := iterate X n
    match (U.prod V).items.find? (fun e => decide (view t.2 e.1 e.2 ≠ 0)) with
    | none => t
    | some e => (t.1+1,store U V (clear (view t.2) e.1 e.2))

theorem iterate_spec (X : Matrix I J ℚ) (n : ℕ) :
    ((iterate U V X n).1,view (iterate U V X n).2) = rounds (U.prod V).items X n := by
  induction n with
  | zero => simp [iterate,view_store,rounds]
  | succ n ih =>
    rw [rounds,← ih,round,iterate]
    dsimp only
    split <;> rename_i h <;> simp only [h,view_store,save_eq _ (U.prod V).full]

def rank (X : Matrix I J ℚ) := (iterate U V X V.items.length).1

theorem rank_spec (X : Matrix I J ℚ) : rank U V X = X.rank := by
  rw [rank,V.size,← rank_exact _ (U.prod V).full X,← iterate_spec]

variable [Fintype Q] [Fintype A] (S : Enum Q) (L : Enum A) [DecidableEq Q]
  [DecidableEq A] (s : Q → A → Q) (w : Q → A → Fin d → ℤ)

def mask (n : ℕ) (f : (Q × Q) × A → J → ℚ) : Matrix ((Q × Q) × A) J ℚ :=
  let E := blocks S L s n
  Matrix.of fun e => if E e.1 then f e else 0

omit [DecidableEq J] [DecidableEq A] in
theorem mask_rank (n : ℕ) (f : (Q × Q) × A → J → ℚ) (X : Matrix (Edge s n) J ℚ)
    (e : ∀ a : Edge s n, f (a.1.val,a.2) = X.row a) :
    (mask S L s n f).rank = X.rank := by
  classical
  let Y := mask S L s n f
  have yes (x : Q × Q) (a : A) (h : Past.Block s n x.1 x.2) :
      Y.row (x,a) = X.row (⟨x,h⟩,a) := by
    change (if blocks S L s n x then f (x,a) else 0) = _
    rw [if_pos ((blocks_iff S L s n x.1 x.2).mpr h)]
    exact e (⟨x,h⟩,a)
  have span : Submodule.span ℚ (Set.range Y.row) = Submodule.span ℚ (Set.range X.row) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,a⟩,rfl⟩
      by_cases h : Past.Block s n x.1 x.2
      · exact Submodule.subset_span ⟨_,(yes x a h).symm⟩
      have off : Y.row (x,a) = 0 := if_neg (mt (blocks_iff S L s n x.1 x.2).mp h)
      rw [off]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨x,h⟩,a⟩,rfl⟩
      exact Submodule.subset_span ⟨_,yes x a h⟩
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row,span]

def edgeB (e : (Q × Q) × A) : Q → ℚ :=
  Pi.single e.1.1 1 - Pi.single e.1.2 1 -
    (Pi.single (s e.1.1 e.2) 1 - Pi.single (s e.1.2 e.2) 1)

def edgeY (e : (Q × Q) × A) : Fin d → ℚ :=
  asRat d (w e.1.1 e.2) - asRat d (w e.1.2 e.2)

def edgeBY (e : (Q × Q) × A) : Q ⊕ Fin d → ℚ :=
  Sum.elim (edgeB s e) (edgeY w e)

def evaluate (K : ℕ) : ℕ × ℕ :=
  let n := min (K-1) (S.items.length-1)
  let rows := (S.prod S).prod L
  let t := fastTable S L s w
  let F := rank rows (numbers d) (Matrix.of t.read)
  let E := blocks S L s n
  let big := rank rows (S.sum (numbers d)) (Matrix.of fun e =>
    if E e.1 then edgeBY s w e else 0)
  let small := rank rows S (Matrix.of fun e => if E e.1 then edgeB s e else 0)
  (F,big-small)

variable (M : System Q A (Fin d))

omit [Fintype Q] [Fintype A] [DecidableEq A] in
theorem edgeB_eq (n : ℕ) (e : Edge M.step n) :
    edgeB M.step (e.1.val,e.2) = (B M n).row e := by
  ext i
  simp only [edgeB,B,Matrix.row_apply,Matrix.of_apply,boundary,Pi.sub_apply,Pi.single_apply]
  split_ifs <;> rfl

omit [Fintype Q] [Fintype A] [DecidableEq A] in
theorem edgeBY_eq (n : ℕ) (e : Edge M.step n) :
    edgeBY M.step M.weight (e.1.val,e.2) = (BY M n).row e := by
  rw [edgeBY,edgeB_eq M n e]
  rfl

theorem evaluate_eq (K : ℕ) (z : Q → Vec d) (norm : Normal M.step (pay M) z) :
    evaluate S L M.step M.weight K = (h M,r M z K) := by
  let n := min (K-1) (Fintype.card Q-1)
  unfold evaluate
  rw [S.size]
  let rows := (S.prod S).prod L
  change (rank rows (numbers d) (fast S L M.step M.weight),
    rank rows (S.sum (numbers d)) (mask S L M.step n (edgeBY M.step M.weight))
      - rank rows S (mask S L M.step n (edgeB M.step))) = _
  simp only [rank_spec,fast_rank,
    mask_rank S L M.step n _ _ (edgeBY_eq M n),mask_rank S L M.step n _ _ (edgeB_eq M n),
    r_formula M z norm K,n]

end SSM.TwoScale.Compute.Program

#print axioms SSM.TwoScale.Compute.Program.evaluate_eq
