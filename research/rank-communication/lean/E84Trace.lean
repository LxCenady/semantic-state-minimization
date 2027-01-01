import E84Wire

/-! The E85 inner body has a four-byte bit count at each split. Both
parties already know the child sizes. Exterior state metadata excluded. -/
namespace E84.Arith

structure SplitFrame where
  n : ℕ
  k : ℕ
  xs : List Bool
  r : ℕ
  w : ℕ
  p : ℕ
  d : ℕ
  legal : k≤n
  small : n≤limit
  trace : Run n k 0 (4*Q) xs r w
  tally : Tally r p d

namespace SplitFrame
def width (a : SplitFrame) := finish a.n a.k a.p a.d
def choices (a : SplitFrame) := a.n.choose a.k
def size (a : SplitFrame) := 4+bytes a.width

lemma frame_bound (a : SplitFrame) : 8*a.size ≤ bits a.choices+41 := by
  have h : a.width ≤ bits a.choices+2 := terminated a.small a.trace a.tally
  unfold size bytes
  omega

lemma field_fits (a : SplitFrame) : a.width < 2^32 := by
  have h : a.width ≤ bits a.choices+2 := terminated a.small a.trace a.tally
  have he : bits a.choices ≤ a.n := fits.mpr (by
    have ht : a.choices ≤ ∑ j ∈ Finset.range (a.n+1), a.n.choose j :=
      Finset.single_le_sum (f:=a.n.choose) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le a.legal))
    rw [Nat.sum_range_choose] at ht
    exact ht)
  have hn := a.small
  unfold limit at hn
  omega

lemma sum_bound (L : List SplitFrame) :
    8*(L.map size).sum ≤ ((L.map choices).map bits).sum+41*L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := frame_bound a
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

/-- The overhead above the ideal joint fixed-width reference is additive,
not multiplicative, for *any* ordered list of such packets. -/
theorem ledger (L : List SplitFrame) :
    8*(L.map size).sum ≤ bits (L.map choices).prod+41*L.length+(L.length-1) := by
  have hp : ∀ i ∈ L.map choices, 0 < i := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.choose_pos a.legal
  have hh := (rounding_sum _ hp).2
  rw [List.length_map] at hh
  have := sum_bound L
  omega

theorem rolling (L : List SplitFrame) {A C : List ℕ} (h : Refines A C (L.map choices)) :
    8*(L.map size).sum ≤ bits (extensions A C)+41*L.length+(L.length-1) := by
  rw [← h.count]
  exact ledger L
end SplitFrame
end E84.Arith
