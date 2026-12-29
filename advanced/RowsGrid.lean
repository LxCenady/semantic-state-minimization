import RowsBasis

/-! Equal-index grids for exact row profiles. The serialized inputs have
the same length as well as the same pooled histogram. -/
namespace SSM.Rows
open SSM.Window SSM.Exposed
noncomputable section
open scoped Classical
variable {A E B : Type} {K C r m : ℕ}

def price (w : List A) := w.length + 1

theorem price_serialize (xs : Batch A) : (serialize xs).length = score price xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x.map some ++ [none]) ++ serialize xs).length = price x + score price xs
    simp [price,ih]
    omega

def repeatRows (xs : Batch A) (k : ℕ) := (List.replicate k xs).flatten

theorem repeat_score [AddCommMonoid B] (f : List A → B) (xs : Batch A) (k : ℕ) :
    score f (repeatRows xs k) = k • score f xs := by
  induction k with
  | zero => simp [score,repeatRows]
  | succ k ih =>
    change score f (xs ++ repeatRows xs k) = _
    rw [score_add,ih,succ_nsmul,add_comm]

def mix (x y : Batch A) (i : Fin (m+1)) :=
  repeatRows x i.val ++ repeatRows y (m-i.val)

theorem mix_eq [AddCommMonoid B] (f : List A → B) {xs ys : Batch A}
    (same : score f xs = score f ys) (i : Fin (m+1)) :
    score f (mix xs ys i) = m • score f ys := by
  rw [mix,score_add,repeat_score,repeat_score,same,← add_nsmul,Nat.add_sub_of_le (by omega)]

theorem mix_diff [AddCommGroup E] [Module ℚ E] (f : List A → E) (xs ys : Batch A)
    (i : Fin (m+1)) :
    score f (mix xs ys i) =
      (i.val : ℚ) • (score f xs - score f ys) + m • score f ys := by
  rw [mix,score_add,repeat_score,repeat_score,Nat.cast_smul_eq_nsmul,nsmul_sub]
  have h : i.val • score f ys + (m-i.val) • score f ys = m • score f ys := by
    rw [← add_nsmul,Nat.add_sub_of_le (by omega)]
  rw [← h]
  abel

def pack (x y : Fin r → Batch A) (z : Fin r → Fin (m+1)) :=
  (Finset.univ : Finset (Fin r)).toList.flatMap (fun i => mix (x i) (y i) (z i))

theorem pack_score [AddCommMonoid B] (f : List A → B) (x y : Fin r → Batch A)
    (z : Fin r → Fin (m+1)) :
    score f (pack x y z) = ∑ i, score f (mix (x i) (y i) (z i)) := by
  let t := fun i => mix (x i) (y i) (z i)
  have h (l : List (Fin r)) : score f (l.flatMap t) = (l.map (fun i => score f (t i))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,score_add,ih,List.map_cons,List.sum_cons]
  rw [pack,h,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

variable [AddCommGroup E] [Module ℚ E] (f : List A → E)

structure Pairs (f : List A → E) (K C r : ℕ) where
  x : Fin r → Batch A
  y : Fin r → Batch A
  same : ∀ i, pooled K (x i) = pooled K (y i)
  cost : ∀ i, score price (x i) = score price (y i)
  bound : ∀ i, score price (y i) ≤ C
  independent : LinearIndependent ℚ (fun i => score f (x i) - score f (y i))

theorem pairs_exist [FiniteDimensional ℚ E] (zero : f [] = 0) (single : ∀ a, f [a] = 0)
    (short : tailSpace f K = Submodule.span ℚ
      {v | ∃ w, K < w.length ∧ w.length ≤ C ∧ eta f w = v}) :
    Nonempty (Pairs f K (2*C) (rho f K)) := by
  obtain ⟨w,l,li⟩ := independent_short f short
  have decomp (i : Fin (rho f K)) : ∃ a b v, w i = a::(v++[b]) := by
    have h := two_letters zero single (li.ne_zero i)
    cases e : w i with
    | nil => simp [e] at h
    | cons a x =>
      rcases List.eq_nil_or_concat x with rfl|⟨v,b,hv⟩
      · simp [e] at h
      · exact ⟨a,b,v,by rw [hv,List.concat_eq_append]⟩
  choose a b v eq using decomp
  have len (i) : K < (v i).length + 2 ∧ (v i).length + 2 ≤ C := by
    simpa [eq] using l i
  refine ⟨⟨fun i => pairL (a i) (b i) (v i), fun i => pairR (a i) (b i) (v i),
    fun i => equal_pair _ _ _ (len i).1,?_,?_,?_⟩⟩
  · intro i
    rw [← price_serialize,← price_serialize,(pair_cost _ _ _).1,(pair_cost _ _ _).2]
  · intro i
    rw [← price_serialize,(pair_cost _ _ _).2]
    exact Nat.mul_le_mul_left _ (len i).2
  · simpa only [score_pair,← eq] using li

namespace Pairs
variable {f} (d : Pairs f K C r)

def word (z : Fin r → Fin (m+1)) := serialize (pack d.x d.y z)

theorem size (z : Fin r → Fin (m+1)) :
    (d.word z).length = ∑ i, m * score price (d.y i) := by
  rw [word,price_serialize,pack_score]
  exact Finset.sum_congr rfl fun i _ => (mix_eq price (d.cost i) (z i)).trans (by simp)

theorem cost_bound (z : Fin r → Fin (m+1)) :
    (d.word z).length ≤ r*m*C := by
  rw [size]
  calc
    _ ≤ ∑ _i : Fin r, m*C := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (d.bound i)
    _ = _ := by simp [Nat.mul_assoc]

theorem common_table (z : Fin r → Fin (m+1)) :
    pooled K (rows (d.word z)) = ∑ i, m • pooled K (d.y i) := by
  rw [word,pooled_serialize]
  change score (hist K) (pack d.x d.y z) = _
  rw [pack_score]
  exact Finset.sum_congr rfl fun i _ => mix_eq (hist K) (d.same i) (z i)

theorem distinct (zero : f [] = 0) :
    Function.Injective (fun z : Fin r → Fin (m+1) => score f (rows (d.word z))) := by
  intro z t e
  simp only [word,score_serialize f zero,pack_score,mix_diff,Finset.sum_add_distrib,
    add_left_inj] at e
  funext i
  exact Fin.ext (by exact_mod_cast d.independent.eq_coords_of_eq e i)

include d in
/-- The lower-bound observer may see the length as well as the pooled table.
Even an arbitrary history encoder must distinguish the whole grid. -/
theorem lower (zero : f [] = 0) {N : ℕ} (fit : r*m*C ≤ N)
    {S : Type} [Fintype S] (encode : Stream A → S)
    (read : S → ℕ → Table A → E)
    (ok : ∀ x, x.length ≤ N → read (encode x) x.length (pooled K (rows x)) = score f (rows x)) :
    (m+1)^r ≤ Fintype.card S := by
  have inj : Function.Injective (fun z : Fin r → Fin (m+1) => encode (d.word z)) := by
    intro z t e
    apply d.distinct zero
    dsimp only
    rw [← ok _ ((d.cost_bound z).trans fit),← ok _ ((d.cost_bound t).trans fit),
      show encode (d.word z) = encode (d.word t) from e,size,size,common_table,common_table]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

end Pairs
end
end SSM.Rows
#print axioms SSM.Rows.pairs_exist
#print axioms SSM.Rows.Pairs.distinct
#print axioms SSM.Rows.Pairs.lower
