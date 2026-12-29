import OrderedRefinementRank

/-! All globally compatible boundaries are realized by actual sorted columns
of the fixed distinguishable cells. -/
namespace SSM.OrderedRefinement.Plan
open SSM.OrderedWorkload

variable {n g : ℕ} (p : Plan n g)

abbrev Column := Snapshot p.Cell n

def passing (x : p.Column) (c : p.Cell) :=
  Finset.univ.filter (fun i => x.val i ≤ c)

def count (x : p.Column) (c : p.Cell) := (p.passing x c).card

theorem count_mono (x : p.Column) : Monotone (p.count x) := by
  intro c d h
  exact Finset.card_le_card (show p.passing x c ⊆ p.passing x d from
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩)

theorem count_bound (x : p.Column) (c : p.Cell) : p.count x c ≤ n := by
  simpa [count] using Finset.card_le_univ (p.passing x c)

theorem passes (x : p.Column) (c : p.Cell) (i : Fin n) :
    i.val < p.count x c ↔ x.val i ≤ c := by
  have down : ∀ j k : Fin n, j ≤ k → k ∈ p.passing x c → j ∈ p.passing x c :=
    fun _ _ h hk => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(x.property h).trans (Finset.mem_filter.mp hk).2⟩
  rw [count,below_card_iff _ down]
  simp [passing]

/-- The encoder may see the entire column. The only restriction is the
known old answers. -/
abbrev Input := {x : p.Column // ∀ j, p.count x (p.anchor j) = p.hi j}

def evaluate (x : p.Input) : p.Extension :=
  ⟨p.count x.val,p.count_mono x.val,x.property⟩

def candidates (e : p.Extension) (i : Fin n) :=
  Finset.univ.filter (fun c => i.val < e.boundary c)

theorem can_choose (e : p.Extension) (i : Fin n) : (p.candidates e i).Nonempty := by
  cases g with
  | zero =>
    have h : n = 0 := p.last.symm.trans p.first
    exact Fin.elim0 (Fin.cast h i)
  | succ g =>
    refine ⟨p.anchor (Fin.last g),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [e.fixed,show p.hi (Fin.last g) = n from p.last]
    exact i.isLt

def assign (e : p.Extension) (i : Fin n) : p.Cell :=
  (p.candidates e i).min' (p.can_choose e i)

theorem assigned (e : p.Extension) (i : Fin n) : i.val < e.boundary (p.assign e i) :=
  (Finset.mem_filter.mp (Finset.min'_mem (p.candidates e i) (p.can_choose e i))).2

theorem assign_le (e : p.Extension) (i : Fin n) (c : p.Cell) :
    p.assign e i ≤ c ↔ i.val < e.boundary c := by
  refine ⟨fun h => (p.assigned e i).trans_le (e.mono h),?_⟩
  intro h
  exact Finset.min'_le (p.candidates e i) c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

def realize (e : p.Extension) : p.Column :=
  ⟨p.assign e,fun i j h =>
    (p.assign_le e i _).mpr (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h) (p.assigned e j))⟩

theorem realize_count (e : p.Extension) (c : p.Cell) :
    p.count (p.realize e) c = e.boundary c := by
  have bd : e.boundary c ≤ n := (p.upper e c.seg c.slot).trans (p.hi_bound c.seg)
  apply Chain.equal_of_cuts (p.count_bound _ _) bd
  intro i
  exact (p.passes _ c i).trans (p.assign_le e i c)

def lift (e : p.Extension) : p.Input :=
  ⟨p.realize e,fun j => (p.realize_count e _).trans (e.fixed j)⟩

theorem evaluate_lift (e : p.Extension) : p.evaluate (p.lift e) = e :=
  Extension.ext (funext (p.realize_count e))

theorem lift_evaluate (x : p.Input) : p.lift (p.evaluate x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change p.assign (p.evaluate x) i = x.val.val i
  apply le_antisymm
  · exact (p.assign_le _ _ _).mpr ((p.passes _ _ _).mpr le_rfl)
  · exact (p.passes _ _ _).mp (p.assigned (p.evaluate x) i)

def cells : p.Input ≃ p.Extension :=
  ⟨p.evaluate,p.lift,p.lift_evaluate,p.evaluate_lift⟩

def inputCodec : p.Input ≃ Fin p.states := p.cells.trans p.codec

end SSM.OrderedRefinement.Plan
#print axioms SSM.OrderedRefinement.Plan.realize_count
#print axioms SSM.OrderedRefinement.Plan.cells
#print axioms SSM.OrderedRefinement.Plan.inputCodec
