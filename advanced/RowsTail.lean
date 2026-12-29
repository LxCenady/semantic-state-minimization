import RowsData

/-! The residual subspace for pooled row scores and the two-row witnesses. -/
namespace SSM.Rows
open SSM.Window SSM.Exposed
noncomputable section
open scoped Classical

variable {A E : Type} [AddCommGroup E] [Module ℚ E] (f : List A → E)

def tailSpace (K : ℕ) : Submodule ℚ E :=
  Submodule.span ℚ {u | ∃ w : List A, K < w.length ∧ eta f w = u}

def rho (K : ℕ) := Module.finrank ℚ (tailSpace f K)

theorem tail_mono : Antitone (tailSpace f) := by
  intro j k h
  apply Submodule.span_mono
  rintro v ⟨w,l,rfl⟩
  exact ⟨w,h.trans_lt l,rfl⟩

section Estimate
variable [Fintype A]

theorem layer_mem {j K : ℕ} (h : K < j) (t : Table A) :
    layer f j t ∈ tailSpace f K := by
  apply Submodule.sum_mem
  intro w hw
  exact Submodule.smul_of_tower_mem _ (t w)
    (Submodule.subset_span ⟨w,((mem_words _ _).mp hw).symm ▸ h,rfl⟩)

theorem table_diff (K m : ℕ) (le : K ≤ m) (t : Table A) :
    table f m t - table f K t ∈ tailSpace f K := by
  induction m,le using Nat.le_induction with
  | base => rw [sub_self]; exact Submodule.zero_mem _
  | succ m le ih =>
    have e : table f (m+1) t = table f m t + layer f (m+1) t := Finset.sum_range_succ _ _
    rw [e,add_sub_right_comm]
    exact Submodule.add_mem _ ih (layer_mem f (Nat.lt_succ_of_le le) _)

omit [Module ℚ E] in
theorem table_truncate (K m : ℕ) (le : K ≤ m) (w : List A) :
    table f K (hist m w) = table f K (hist K w) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro v hv
  have len := (mem_words _ _).mp hv
  have hi' := Finset.mem_range.mp hi
  rw [hist,hist,if_pos (by omega : 1 ≤ v.length ∧ v.length ≤ m),
    if_pos (by omega : 1 ≤ v.length ∧ v.length ≤ K)]

theorem residual (zero : f [] = 0) (K : ℕ) (w : List A) :
    f w - table f K (hist K w) ∈ tailSpace f K := by
  let m := max K w.length
  have h := table_diff f K m (le_max_left _ _) (hist m w)
  rw [full f zero le_rfl w (le_max_right _ _),table_truncate f K m (le_max_left _ _)] at h
  exact h

theorem pooled_residual (zero : f [] = 0) (K : ℕ) (xs : Batch A) :
    score f xs - table f K (pooled K xs) ∈ tailSpace f K := by
  induction xs with
  | nil =>
    have h : table f K (pooled K []) = 0 := by simp [table,layer,pooled]
    rw [h]
    simp [score]
  | cons w xs ih =>
    change f w + score f xs - table f K (hist K w + pooled K xs) ∈ _
    rw [table_add,add_sub_add_comm]
    exact Submodule.add_mem _ (residual f zero K w) ih

theorem same_table (zero : f [] = 0) {K : ℕ} {xs ys : Batch A}
    (eq : pooled K xs = pooled K ys) : score f xs - score f ys ∈ tailSpace f K := by
  have h := pooled_residual f zero K xs
  rw [eq] at h
  simpa only [sub_sub_sub_cancel_right] using
    Submodule.sub_mem _ h (pooled_residual f zero K ys)

end Estimate

def pairL (a b : A) (v : List A) : Batch A := [a::(v++[b]),v]
def pairR (a b : A) (v : List A) : Batch A := [a::v,v++[b]]

theorem equal_pair {K : ℕ} (a b : A) (v : List A) (len : K < v.length+2) :
    pooled K (pairL a b v) = pooled K (pairR a b v) := by
  funext u
  simp only [pooled,pairL,pairR,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Pi.add_apply]
  by_cases ok : 1 ≤ u.length ∧ u.length ≤ K
  · have ne : u ≠ (a::v)++[b] := by intro e; simp [e] at ok; omega
    have h := prefix_snoc u (a::v) b
    rw [if_neg ne,add_zero,List.cons_append] at h
    simp only [hist,if_pos ok,occurs,h]
    omega
  · simp [hist,ok]

omit [Module ℚ E] in
theorem score_pair (a b : A) (v : List A) :
    score f (pairL a b v) - score f (pairR a b v) = eta f (a::(v++[b])) := by
  have h : (a::(v++[b])).dropLast = a::v := List.dropLast_concat (l₁:=a::v)
  simp only [score,pairL,pairR,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,eta_expansion,h,List.tail_cons]
  abel

theorem pair_cost (a b : A) (v : List A) :
    (serialize (pairL a b v)).length = 2 * (v.length+2) ∧
    (serialize (pairR a b v)).length = 2 * (v.length+2) := by
  simp [serialized_cost,pairL,pairR,letters]
  omega

omit [Module ℚ E] in
/-- Every nontrivial long interaction can be witnessed at a row boundary.
The final empty row after a separator contributes zero. -/
theorem witness (zero : f [] = 0) (K : ℕ) (w : List A)
    (long : K < w.length) (two : 2 ≤ w.length) :
    ∃ x y : Stream A, x.length = 2*w.length ∧ y.length = 2*w.length ∧
      pooled K (rows x) = pooled K (rows y) ∧
      score f (rows x) - score f (rows y) = eta f w := by
  cases w with
  | nil => simp at two
  | cons a v =>
    induction v using List.reverseRecOn with
    | nil => simp at two
    | append_singleton v b _ =>
      have len : (a::(v++[b])).length = v.length+2 := by simp
      rw [len] at long ⊢
      refine ⟨serialize (pairL a b v),serialize (pairR a b v),
        (pair_cost a b v).1,(pair_cost a b v).2,?_,?_⟩
      · rw [pooled_serialize,pooled_serialize,equal_pair a b v long]
      · rw [score_serialize f zero,score_serialize f zero,score_pair]

end
end SSM.Rows
#print axioms SSM.Rows.pooled_residual
#print axioms SSM.Rows.equal_pair
#print axioms SSM.Rows.witness
