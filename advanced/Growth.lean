import StreamingBridge

/-! Counting distinct configurations reached by *all* words of length at most N.
The bounds are finite inequalities. Constants are chosen before the horizon. -/
namespace SSM.Growth
open SSM.StreamingBridge SSM.FixedMatrix SSM.RationalKernel SSM.RankThreePolynomial
open scoped BigOperators
noncomputable section
open scoped Classical

variable {m n k : ℕ}

def words (n : ℕ) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | N+1 => insert [] (Finset.univ.biUnion fun a => (words n N).image (List.cons a))

theorem mem_words (w : List (Fin n)) (N : ℕ) : w ∈ words n N ↔ w.length ≤ N := by
  induction N generalizing w with
  | zero => simp [words]
  | succ N ih => cases w <;> simp [words, ih]

def reached {β : Type} [DecidableEq β] (f : List (Fin n) → β) (N : ℕ) : ℕ := by
  classical
  exact ((words n N).image f).card

theorem decoded_le {α β : Type} [DecidableEq α] [DecidableEq β] {f : List (Fin n) → α} {g : List (Fin n) → β}
    (N : ℕ) (d : α → β) (ok : ∀ w, w.length ≤ N → d (f w) = g w) :
    reached g N ≤ reached f N := by
  classical
  apply Finset.card_le_card_of_surjOn d
  rintro _ hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨f w, Finset.mem_image.mpr ⟨w,hw,rfl⟩,ok w ((mem_words w N).mp hw)⟩

def totals (A : Matrix (Fin m) (Fin n) ℚ) (w : List (Fin n)) : Fin m → ℚ :=
  fun i => form (A i) (asRat n (counts w))

theorem totals_append (A : Matrix (Fin m) (Fin n) ℚ) (v w : List (Fin n)) :
    totals A (v ++ w) = totals A v + totals A w := by
  have eq : asRat n (counts (v ++ w)) = asRat n (counts v) + asRat n (counts w) := by
    funext j
    simp [asRat,counts]
  funext i
  simp only [totals, eq, map_add, Pi.add_apply]

theorem totals_nil (A : Matrix (Fin m) (Fin n) ℚ) : totals A [] = 0 := by
  have eq : asRat n (counts ([] : List (Fin n))) = 0 := by ext; simp [asRat,counts]
  ext i
  simp [totals,eq]

theorem totals_copies (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (t : ℕ) :
    totals A (List.replicate t j) = (t : ℚ) • A.col j := by
  induction t with
  | zero => simp [totals_nil]
  | succ t ih =>
    rw [List.replicate_succ', totals_append, ih]
    have e : totals A [j] = A.col j := by
      funext i
      have h := counter_update A [] j i
      change totals A [j] i = totals A [] i + A i j at h
      simpa [totals_nil,Matrix.col] using h
    rw [e,Nat.cast_succ,add_smul,one_smul]

theorem box_word (A : Matrix (Fin m) (Fin n) ℚ) {ι : Type} (j : ι → Fin n)
    (t : ι → ℕ) (B : ℕ) (hb : ∀ i, t i ≤ B) (s : Finset ι) :
    ∃ w, w.length ≤ B * s.card ∧ totals A w = ∑ i ∈ s, (t i : ℚ) • A.col (j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [totals_nil]⟩
  | @insert i s hi ih =>
    obtain ⟨w,hw,eq⟩ := ih
    refine ⟨(List.replicate (t i) (j i)) ++ w, ?_, ?_⟩
    · rw [List.length_append,List.length_replicate,Finset.card_insert_of_not_mem hi,Nat.mul_succ]
      have := hb i
      omega
    · rw [totals_append,totals_copies,eq,Finset.sum_insert hi]

/-- Choose actual columns. The empty family gives a singleton box at rank zero. -/
theorem box_lower (A : Matrix (Fin m) (Fin n) ℚ) (N B : ℕ) (h : B*A.rank ≤ N) :
    (B+1)^A.rank ≤ reached (totals A) N := by
  classical
  obtain ⟨b,sub,span,ind⟩ := exists_linearIndependent ℚ (Set.range A.col)
  letI : Fintype b := ((Set.finite_range A.col).subset sub).fintype
  have card : A.rank = Fintype.card b := by
    rw [Matrix.rank_eq_finrank_span_cols,← span]
    have eq : Set.range (fun i : b => i.val) = b := by ext i; simp
    have hcard := finrank_span_eq_card ind
    rw [eq] at hcard
    exact hcard
  choose j hj using fun i : b => sub i.property
  have make (t : b → Fin (B+1)) :
      ∃ w ∈ words n N, totals A w = ∑ i : b, (t i : ℚ) • i.val := by
    obtain ⟨w,len,eq⟩ := box_word A j (fun i => (t i).val) B
      (fun i => Nat.le_of_lt_succ (t i).isLt) Finset.univ
    refine ⟨w,(mem_words w N).mpr ?_,?_⟩
    · rw [Finset.card_univ,← card] at len
      exact len.trans h
    · simpa only [hj] using eq
  choose w hw eq using make
  have inj : Function.Injective (fun t => totals A (w t)) := by
    intro t u he
    have same := (Fintype.linearIndependent_iffₛ.mp ind)
      (fun i => (t i : ℚ)) (fun i => (u i : ℚ)) ((eq t).symm.trans (he.trans (eq u)))
    funext i
    apply Fin.ext
    have hi : ((t i).val : ℚ) = ((u i).val : ℚ) := same i
    exact_mod_cast hi
  have le := Finset.card_le_card_of_injOn (s:=Finset.univ)
    (t:=(words n N).image (totals A)) (fun t => totals A (w t))
    (fun t _ => Finset.mem_image.mpr ⟨w t,hw t,rfl⟩) inj.injOn
  unfold reached
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,← card] using le

theorem vector_lower (A : Matrix (Fin m) (Fin n) ℚ) (N : ℕ) :
    (N+1)^A.rank ≤ (A.rank+1)^A.rank * reached (totals A) N := by
  let B := N / (A.rank+1)
  have hb : B * (A.rank+1) ≤ N := Nat.div_mul_le_self _ _
  have hsmall : B*A.rank ≤ N := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hb
  have hlarge : N+1 ≤ (A.rank+1)*(B+1) := by
    rw [mul_comm]
    exact Nat.lt_of_not_ge fun h =>
      (Nat.not_succ_le_self B) ((Nat.le_div_iff_mul_le (Nat.succ_pos A.rank)).mpr h)
  calc
    _ ≤ ((A.rank+1)*(B+1))^A.rank := Nat.pow_le_pow_left hlarge _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (box_lower A N B hsmall)

/-- Clear a rational row once. The shifted integer is used only to count values. -/
theorem row_codes (a : Fin n → ℚ) :
    ∃ K : ℕ, ∀ N : ℕ, ∃ d : Fin (K*(N+1)) → ℚ,
      ∀ w : List (Fin n), w.length ≤ N → ∃ t, d t = form a (asRat n (counts w)) := by
  obtain ⟨b,bne,v,hv⟩ := clear_denominators n a
  let C := ∑ i, (v i).natAbs
  refine ⟨2*C+1, ?_⟩
  intro N
  refine ⟨fun t => (((t.val : ℤ) - (C*N : ℕ) : ℤ) : ℚ) / b, ?_⟩
  intro w h
  let z : ℤ := ∑ j, v j * counts w j
  have bound : |z| ≤ ((C*N : ℕ) : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold C
    rw [Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [abs_mul,counts,Int.abs_natCast,Nat.cast_mul,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (List.count_le_length.trans h)) (abs_nonneg _)
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have size : (2*C+1)*(N+1) = 2*(C*N)+2*C+N+1 := by ring
  let t : Fin ((2*C+1)*(N+1)) := ⟨(z + (C*N : ℕ)).toNat, by rw [size]; omega⟩
  have et : (t.val : ℤ) - (C*N : ℕ) = z := by dsimp [t]; omega
  refine ⟨t,?_⟩
  change (((t.val : ℤ) - (C*N : ℕ) : ℤ) : ℚ) / b = _
  rw [et, div_eq_iff (by exact_mod_cast bne : (b : ℚ) ≠ 0)]
  change (↑(∑ j, v j * counts w j) : ℚ) = (∑ j, a j * (counts w j : ℚ)) * b
  rw [Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (v j : ℚ) = b * a j := congrFun hv j
  rw [Int.cast_mul,hj]
  ring

theorem vector_upper (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ C : ℕ, ∀ N, reached (totals A) N ≤ C*(N+1)^A.rank := by
  obtain ⟨u,v,fac⟩ := matrix_factors_of_rank m n A.rank A le_rfl
  choose K hK using fun i : Fin A.rank => row_codes (fun j => v j i)
  let L := Finset.univ.sup K
  refine ⟨L^A.rank,?_⟩
  intro N
  choose d hd using fun i => hK i N
  let get (i : Fin A.rank) (t : Fin (L*(N+1))) :=
    if h : t.val < K i * (N+1) then d i ⟨t.val,h⟩ else 0
  let decode (t : Fin A.rank → Fin (L*(N+1))) (i : Fin m) := ∑ r, u i r * get r (t r)
  have cover : Set.SurjOn decode (↑(Finset.univ : Finset (Fin A.rank → Fin (L*(N+1)))))
      ↑((words n N).image (totals A)) := by
    rintro _ hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    choose t ht using fun i => hd i w ((mem_words w N).mp hw)
    have bound (i) : (t i).val < L*(N+1) :=
      lt_of_lt_of_le (t i).isLt (Nat.mul_le_mul_right _ (Finset.le_sup (f:=K) (Finset.mem_univ i)))
    let y (i) : Fin (L*(N+1)) := ⟨(t i).val,bound i⟩
    refine ⟨y, Finset.mem_univ _, ?_⟩
    funext i
    have hg (r) : get r (y r) = form (fun j => v j r) (asRat n (counts w)) := by
      simpa only [get,y,dif_pos (t r).isLt] using ht r
    simp only [decode,hg,totals,form,LinearMap.coe_mk,AddHom.coe_mk]
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← fac]
  have le := Finset.card_le_card_of_surjOn decode cover
  simpa only [reached,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,mul_pow] using le

/-- Arbitrary control labels can depend on the entire word. Their alphabet is
fixed independently of N. The estimate in particular applies to online control. -/
def configurations (A : Matrix (Fin k) (Fin n) ℚ) {c : ℕ}
    (ctrl : List (Fin n) → Fin c) (w : List (Fin n)) := (totals A w, ctrl w)

theorem fixed_growth (A : Matrix (Fin k) (Fin n) ℚ) {c : ℕ}
    (ctrl : List (Fin n) → Fin c) :
    ∃ C : ℕ, ∀ N,
      (N+1)^A.rank ≤ (A.rank+1)^A.rank * reached (configurations A ctrl) N ∧
      reached (configurations A ctrl) N ≤ C*(N+1)^A.rank := by
  obtain ⟨B,upper⟩ := vector_upper A
  refine ⟨c*B,fun N => ⟨?_,?_⟩⟩
  · exact (vector_lower A N).trans (Nat.mul_le_mul_left _
      (decoded_le N Prod.fst (fun _ _ => rfl)))
  · let s := (words n N).image (totals A)
    have sub : (words n N).image (configurations A ctrl) ⊆ s ×ˢ Finset.univ := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨w,hw,rfl⟩,Finset.mem_univ _⟩
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,mul_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ (upper N)

/-- Necessity at the rank of the *actual* A, even with history-aware labels.
Compress its rows by factorization, then use the word-to-count bridge. -/
theorem valid_rank (P : Table m n) (A : Matrix (Fin k) (Fin n) ℚ) {c : ℕ}
    (ctrl : List (Fin n) → Fin c) (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ)
    (ok : ∀ w i, read (totals A w) (ctrl w) i = answer P i (counts w)) :
    CompletionRankLE P A.rank := by
  obtain ⟨u,v,fac⟩ := matrix_factors_of_rank k n A.rank A le_rfl
  let V : Matrix (Fin A.rank) (Fin n) ℚ := fun r j => v j r
  let expand (z : Fin A.rank → ℚ) (i : Fin k) := ∑ r, u i r * z r
  refine fixed_valid_completion P A.rank (words_to_counts P A.rank V c ctrl
    (fun z => read (expand z)) ?_)
  intro w i
  have eq : expand (totals V w) = totals A w := by
    funext l
    simp only [expand,totals,form,LinearMap.coe_mk,AddHom.coe_mk,V]
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul,← fac]
  exact (congrArg (fun z => read z (ctrl w) i) eq).trans (ok w i)

def LeastRank (P : Table m n) (r : ℕ) : Prop :=
  CompletionRankLE P r ∧ ∀ k, CompletionRankLE P k → r ≤ k

theorem least_exists (P : Table m n) : ∃ r, LeastRank P r := by
  have ex : ∃ k, CompletionRankLE P k := by
    let M : Matrix (Fin m) (Fin n) ℚ := row P
    refine ⟨M.rank,M,le_rfl,?_⟩
    intro i j a e
    simp [M,row,e]
  exact ⟨Nat.find ex, Nat.find_spec ex,fun k hk => Nat.find_min' ex hk⟩

theorem best_fixed (P : Table m n) (r : ℕ) (hr : LeastRank P r) :
    (∀ k, StreamingValid P k → r ≤ k) ∧
    ∃ (A : Matrix (Fin r) (Fin n) ℚ) (c : ℕ) (init : Fin c)
      (step : Fin c → Fin n → Fin c) (read : (Fin r → ℚ) → Fin c → Fin m → Option ℚ),
      A.rank = r ∧
      (∀ w i, read (totals A w) (w.foldl step init) i = answer P i (counts w)) ∧
      ∃ C : ℕ, ∀ N, let R := reached (configurations A (fun w => w.foldl step init)) N; (N+1)^r ≤ (r+1)^r * R ∧ R ≤ C*(N+1)^r := by
  refine ⟨fun k hk => hr.2 k ((streaming_summary_iff_completion P k).mp hk),?_⟩
  obtain ⟨A,c,init,step,read,ok⟩ := (streaming_summary_iff_completion P r).mpr hr.1
  have eq := Nat.le_antisymm (Matrix.rank_le_height A)
    (hr.2 _ (valid_rank P A (fun w => w.foldl step init) read ok))
  refine ⟨A,c,init,step,read,eq,ok,?_⟩
  simpa only [eq] using fixed_growth A (fun w => w.foldl step init)

/-- Arbitrary functions of histories include controls that inspect the
counters. For existence at a given k, label-only updates already suffice. -/
theorem history_iff_online (P : Table m n) (k : ℕ) :
    (∃ (A : Matrix (Fin k) (Fin n) ℚ) (c : ℕ)
      (ctrl : List (Fin n) → Fin c) (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ),
      ∀ w i, read (totals A w) (ctrl w) i = answer P i (counts w)) ↔ StreamingValid P k := by
  constructor
  · rintro ⟨A,c,ctrl,read,ok⟩
    exact (streaming_summary_iff_completion P k).mpr
      (fixed_valid_completion P k (words_to_counts P k A c ctrl read ok))
  · rintro ⟨A,c,init,step,read,ok⟩
    exact ⟨A,c,fun w => w.foldl step init,read,ok⟩

end
end SSM.Growth
#print axioms SSM.Growth.best_fixed
#print axioms SSM.Growth.valid_rank
#print axioms SSM.Growth.fixed_growth
