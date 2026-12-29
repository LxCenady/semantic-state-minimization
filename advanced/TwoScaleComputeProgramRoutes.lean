import TwoScaleComputeProgramTables

/-! Deterministic component roots and the fast matrix, padded with zeros
on edges outside a component to use the full list of ordered triples. -/
namespace SSM.TwoScale.Compute.Program
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


variable {I J : Type} [Fintype I] [Fintype J]

theorem padded {P : I → Prop} (X : Matrix {i // P i} J ℚ) (Y : Matrix I J ℚ)
    (yes : ∀ i h, Y.row i = X.row ⟨i,h⟩) (no : ∀ i, ¬ P i → Y.row i = 0) :
    Y.rank = X.rank := by
  classical
  have e : Submodule.span ℚ (Set.range Y.row) = Submodule.span ℚ (Set.range X.row) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : P i
      · exact Submodule.subset_span ⟨⟨i,h⟩,(yes i h).symm⟩
      rw [no i h]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,h⟩,rfl⟩
      exact Submodule.subset_span ⟨i,yes i h⟩
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row,e]

variable [Fintype Q] [Fintype A] (S : Enum Q) (L : Enum A)
  [DecidableEq Q] (s : Q → A → Q)

def found (x : Q) :=
  let tab := access S L s
  S.items.find? fun y => (tab (x,y)).isSome && (tab (y,x)).isSome

theorem found_spec (x : Q) : ∃ y, found S L s x = some y ∧ y ∈ component s x := by
  cases e : found S L s x with
  | none =>
    have a := List.find?_eq_none.mp e x (S.full _)
    exact False.elim (a (Bool.and_eq_true_iff.mpr
      ⟨(access_iff S L s x x).mpr (here _ _),(access_iff S L s x x).mpr (here _ _)⟩))
  | some y =>
    refine ⟨y,rfl,?_⟩
    have h := List.find?_some e
    simpa only [Bool.and_eq_true,access_iff] using h

def root (x : Q) := (found S L s x).getD x

theorem root_mem (x : Q) : root S L s x ∈ component s x := by
  obtain ⟨y,e,h⟩ := found_spec S L s x
  rwa [root,e]

theorem root_same (x y : Q) (h : y ∈ component s x) : root S L s x = root S L s y := by
  have e : found S L s x = found S L s y := by
    unfold found
    apply congrArg (fun f => S.items.find? f)
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,access_iff]
    exact Set.ext_iff.mp (same_component s h) t
  obtain ⟨z,hz,_⟩ := found_spec S L s y
  rw [root,root,e,hz]
  rfl

def route (x : Q) := (access S L s (root S L s x,x)).getD []

theorem route_spec (x : Q) :
    run s (root S L s x) (route S L s x) = x ∧ (route S L s x).length < Fintype.card Q := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp ((access_iff S L s _ _).mpr (root_mem S L s x).2)
  have e := valid S L s h
  have pos := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨x⟩)
  rw [route,h]
  exact ⟨e.1,show w.length < Fintype.card Q by omega⟩

def plan : Routes s where
  root := root S L s
  route := route S L s
  same := root_same S L s
  out x := (route_spec S L s x).1
  back x := (root_mem S L s x).1
  short x := (route_spec S L s x).2

variable (w : Q → A → Fin d → ℤ)

def gain (x : Q × Q) (v : List A) := path s w x.1 v - path s w x.2 v

def fastTable : Cache ((Q × Q) × A) (Fin d → ℚ) :=
  let tab := access (S.prod S) L (pairStep s)
  let P := table (S.prod S) 0 fun x =>
    let r := ((S.prod S).items.find? fun y =>
      (tab (x,y)).isSome && (tab (y,x)).isSome).getD x
    gain s w r ((tab (r,x)).getD [])
  table ((S.prod S).prod L) 0 fun (x,a) =>
    let y := pairStep s x a
    if (tab (y,x)).isSome then P x + gain s w x [a] - P y else 0

variable [DecidableEq A]

def fast : Matrix ((Q × Q) × A) (Fin d) ℚ := Matrix.of (fastTable S L s w).read

variable (M : System Q A (Fin d))

theorem fast_rank : (fast S L M.step M.weight).rank = h M := by
  let R := plan (S.prod S) L (graph M)
  rw [h_formula M R]
  apply padded
  · rintro ⟨p,a⟩ h
    have e := (access_iff (S.prod S) L (pairStep M.step) (pairStep M.step p a) p).mpr h
    ext i
    simp only [fast,fastTable,table_eq,Matrix.row_apply,Matrix.of_apply,e,if_true]
    rfl
  · rintro ⟨p,a⟩ h
    have e := mt (access_iff (S.prod S) L (pairStep M.step) (pairStep M.step p a) p).mp h
    ext i
    simp only [fast,fastTable,table_eq,Matrix.row_apply,Matrix.of_apply,if_neg e]

end SSM.TwoScale.Compute.Program

#print axioms SSM.TwoScale.Compute.Program.fast_rank
