import FutureTestsBasis
import TwoScaleComputeProgram

/-! Exact row reduction on experiment lists. The strict triangular part
of a skew form is sufficient even when the domain is thin. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}


def coords (d : ℕ) : Enum (Triangle d) where
  items := (List.finRange (d+1)).flatMap fun i => (List.finRange i.val).map (Sigma.mk i)
  full z := by
    rcases z with ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
  size := by
    simp only [List.length_flatMap,List.length_map,List.length_finRange,← List.ofFn_eq_map,
      List.sum_ofFn,List.length_ofFn,Triangle,Fintype.card_sigma,Fintype.card_fin]

theorem coord_count : Fintype.card (Triangle d) = (d+1).choose 2 := by
  unfold Triangle
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Nat.choose_two_right,← Finset.sum_range_id]
  exact Fin.sum_univ_eq_sum_range (fun i => i) (d+1)

abbrev Key (d : ℕ) := Triangle d → ℚ

variable {I : Type} (key : I → Key d)

def rowRank (l : List I) : ℕ :=
  rank (numbers l.length) (coords d) (Matrix.of fun i => key (l.get i))

def keep : List I → List I
  | [] => []
  | a::l =>
    let b := keep l
    if b.length < rowRank key (a::b) then a::b else b

noncomputable section
open scoped Classical

def space (l : List I) := Submodule.span ℚ (key '' {i | i ∈ l})

theorem rowRank_eq (l : List I) : rowRank key l = Module.finrank ℚ (space key l) := by
  have e : Set.range (Matrix.of fun i => key (l.get i)).row = key '' {i | i ∈ l} := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,l.get_mem i,rfl⟩
    · rintro ⟨t,h,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨i,rfl⟩
  rw [rowRank,rank_spec,Matrix.rank_eq_finrank_span_row,e,space]

theorem space_cons (a : I) (l : List I) :
    space key (a::l) = Submodule.span ℚ {key a} ⊔ space key l := by
  have e : {i | i ∈ a::l} = insert a {i | i ∈ l} := by ext; simp
  rw [space,e,Set.image_insert_eq,Submodule.span_insert,space]

theorem keep_spec (l : List I) :
    keep key l ⊆ l ∧ space key (keep key l) = space key l ∧
    (keep key l).length = Module.finrank ℚ (space key l) := by
  induction l with
  | nil =>
    refine ⟨List.Subset.refl _,rfl,?_⟩
    rw [← rowRank_eq,rowRank,rank_spec]
    exact (Nat.eq_zero_of_le_zero (by
      simpa only [Fintype.card_fin,List.length_nil] using
        Matrix.rank_le_card_height (Matrix.of fun i => key (([] : List I).get i)))).symm
  | cons a l ih =>
    have eq : space key (a::keep key l) = space key (a::l) := by
      rw [space_cons,space_cons,ih.2.1]
    rw [keep]
    split
    · rename_i h
      refine ⟨List.cons_subset_cons _ ih.1,eq,?_⟩
      have hi := Matrix.rank_le_card_height (Matrix.of fun i => key ((a::keep key l).get i))
      have cap : rowRank key (a::keep key l) ≤ (a::keep key l).length := by
        rw [rowRank,rank_spec]
        simpa only [Fintype.card_fin] using hi
      rw [rowRank_eq,eq] at h cap
      rw [List.length_cons] at cap ⊢
      omega
    · rename_i h
      rw [rowRank_eq,eq,ih.2.2] at h
      have e : space key l = space key (a::l) :=
        Submodule.eq_of_le_of_finrank_le (by rw [space_cons]; exact le_sup_right) (le_of_not_gt h)
      exact ⟨ih.1.trans (List.subset_cons_of_subset _ (List.Subset.refl _)),ih.2.1.trans e,
        ih.2.2.trans (congrArg (fun V : Submodule ℚ (Key d) => Module.finrank ℚ V) e)⟩

theorem keep_count (l : List I) : (keep key l).length ≤ (d+1).choose 2 := by
  rw [(keep_spec key l).2.2,← coord_count]
  simpa only [Key,Module.finrank_pi] using (space key l).finrank_le

theorem keep_contains (l : List I) {a : I} (ha : a ∈ l) : key a ∈ space key (keep key l) := by
  rw [(keep_spec key l).2.1]
  exact Submodule.subset_span ⟨_,ha,rfl⟩

end
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.keep_spec
#print axioms SSM.FutureTests.Compute.keep_count
