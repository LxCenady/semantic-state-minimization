import Adaptive
import FixedTable

/-! Example 13 and the distinction between a common summary for all words
and a family of controllers designed separately for each horizon. -/
namespace SSM.Example13
noncomputable section
open scoped Classical BigOperators
open SSM.Growth SSM.Adaptive SSM.StreamingBridge SSM.FixedMatrix SSM.RankThreePolynomial

def P : Table 3 3 := fun i j => (FixedTable.entry i j).map Int.cast

def filling : Matrix (Fin 3) (Fin 3) ℚ := fun i j => FixedTable.completed i j

theorem fits_table : Completion P filling := by
  intro i j a h
  unfold P at h
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  exact congrArg Int.cast (FixedTable.completion_fits i j x hx)

theorem two_factors : filling.rank ≤ 2 := by
  let u (i : Fin 3) : Fin 2 → ℚ := ![1,FixedTable.u i]
  let v (j : Fin 3) : Fin 2 → ℚ := ![1,FixedTable.v j]
  have eq : filling = (fun i j => ∑ a, u i a * v j a : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j
    simp [filling,FixedTable.completion_two_factors,Fin.sum_univ_two,u,v]
  rw [eq]
  exact matrix_rank_of_factors 3 3 2 u v

def toFraction (x : ℚ) : FixedTable.Fraction :=
  ⟨x.num,x.den,by exact_mod_cast x.den_nz⟩

theorem obstruct : ¬ CompletionRankLE P 1 := by
  rintro ⟨M,hM,ok⟩
  obtain ⟨u,v,eq⟩ := matrix_factors_of_rank 3 3 1 M hM
  apply FixedTable.no_one_factor (fun i => toFraction (u i 0)) (fun j => toFraction (v j 0))
  intro i j a e
  have h : u i 0 * v j 0 = (a:ℚ) := by
    simpa [eq] using ok i j (a:ℚ) (by simp [P,e])
  have cross (x y : ℚ) (he : x*y = (a:ℚ)) :
      x.num * y.num = a * ((x.den:ℤ) * (y.den:ℤ)) := by
    have hd : (x.den : ℚ) * (y.den : ℚ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz)
    have t := (div_eq_iff hd).mp (show (x.num:ℚ) * y.num / ((x.den:ℚ) * y.den) = (a:ℚ) by
      rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den, he])
    exact_mod_cast t
  exact cross _ _ h

theorem c_two : LeastRank P 2 := by
  refine ⟨⟨filling,two_factors,fits_table⟩,?_⟩
  rintro k ⟨M,hM,ok⟩
  by_contra! h
  exact obstruct ⟨M,by omega,ok⟩

theorem q_one : q P = 1 := by
  obtain ⟨I,S,full,eq⟩ := q_attained P
  have small : I.card ≤ 1 ∨ S.card ≤ 1 := by
    by_contra! h
    obtain ⟨i,hi,k,hk,ne⟩ := Finset.one_lt_card.mp h.1
    obtain ⟨j,hj,l,hl,nf⟩ := Finset.one_lt_card.mp h.2
    have f : ∀ a ∈ I, ∀ b ∈ S, (FixedTable.entry a b).isSome := by simpa [P] using full
    exact FixedTable.no_rectangle i k j l ne nf ⟨f i hi j hj,f i hi l hl,f k hk j hj,f k hk l hl⟩
  have up : q P ≤ 1 := by
    rw [← eq]
    rcases small with hi | hs
    · exact (Matrix.rank_le_card_height _).trans (by simpa using hi)
    · exact (Matrix.rank_le_card_width _).trans (by simpa using hs)
  have pos : 0 < q P := by
    let S : Finset (Fin 3) := {0}
    have e : block P S 0 0 = 1 := by simp [block,active,S,P,row,FixedTable.specified_one]
    by_contra! low
    have hz : (block P S).rank ≤ 0 :=
      (Finset.le_sup (f:=fun T => (block P T).rank) (Finset.mem_univ S)).trans low
    obtain ⟨u,v,h⟩ := matrix_factors_of_rank 3 3 0 (block P S) hz
    simpa [e] using h 0 0
  omega

theorem separation : q P = 1 ∧ LeastRank P 2 ∧ filling.rank = 2 ∧
    StreamingValid P 2 ∧ ¬ StreamingValid P 1 :=
  ⟨q_one,c_two,Nat.le_antisymm two_factors (c_two.2 _ ⟨filling,le_rfl,fits_table⟩),
   (streaming_summary_iff_completion P 2).mpr c_two.1,
   fun h => obstruct ((streaming_summary_iff_completion P 1).mp h)⟩

/-- Any legal fixed summary incurs this lower bound with a constant depending
only on the number of columns, even if it has redundant counter rows. -/
theorem all_fixed_lower {m n k c r : ℕ} (T : Table m n) (hr : LeastRank T r)
    (A : Matrix (Fin k) (Fin n) ℚ) (ctrl : List (Fin n) → Fin c)
    (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ)
    (ok : ∀ w i, read (totals A w) (ctrl w) i = answer T i (counts w)) (N : ℕ) :
    (N+1)^r ≤ (n+1)^n * reached (configurations A ctrl) N := by
  have h := hr.2 _ (valid_rank T A ctrl read ok)
  have l := Matrix.rank_le_width A
  obtain ⟨_,b⟩ := fixed_growth A ctrl
  exact (Nat.pow_le_pow_right (Nat.succ_pos N) h).trans (((b N).1).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.succ_le_succ l) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) l))))

/-- A genuinely online controller for each single N. Its alphabet size is
allowed to depend on N, and words longer than N are outside the promise. -/
theorem bounded_no_counters {m n : ℕ} (T : Table m n) (N : ℕ) :
    ∃ (A : Matrix (Fin 0) (Fin n) ℚ) (c : ℕ) (init : Fin c)
      (update : Fin c → Fin n → Fin c) (read : (Fin 0 → ℚ) → Fin c → Fin m → Option ℚ),
      ∀ w : List (Fin n), w.length ≤ N →
        ∀ i, read (totals A w) (w.foldl update init) i = answer T i (counts w) := by
  let c := Fintype.card ↥(words n N)
  let e : ↥(words n N) ≃ Fin c := Fintype.equivFin _
  let nil : ↥(words n N) := ⟨[],(mem_words [] N).mpr (Nat.zero_le _)⟩
  let update (s : Fin c) (a : Fin n) :=
    let v := (e.symm s).val ++ [a]
    if hv : v ∈ words n N then e ⟨v,hv⟩ else e nil
  have inv (w : List (Fin n)) (hw : w.length ≤ N) :
      w.foldl update (e nil) = e ⟨w,(mem_words w N).mpr hw⟩ := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      have hw' : w.length ≤ N := by simp at hw; omega
      rw [List.foldl_append,ih hw']
      simp only [List.foldl_cons,List.foldl_nil,update,Equiv.symm_apply_apply,
        dif_pos ((mem_words _ N).mpr hw)]
  refine ⟨0,c,e nil,update,(fun _ s => profile T (e.symm s).val),?_⟩
  intro w hw i
  simp only [inv w hw, Equiv.symm_apply_apply,profile]

theorem no_uniform_zero : ¬ StreamingValid P 0 := by
  intro h
  have := c_two.2 _ ((streaming_summary_iff_completion P 0).mp h)
  omega

end
end SSM.Example13
#print axioms SSM.Example13.separation
#print axioms SSM.Example13.all_fixed_lower
#print axioms SSM.Example13.bounded_no_counters
#print axioms SSM.Example13.no_uniform_zero
