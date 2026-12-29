import OrderedWireLift

/-! Natural-number input labels. Finite alphabets are chosen separately
per book, with no reordering or truncation of any valid input letter. -/
namespace SSM.OrderedWorkload.Wire
open List Runs Conditional

def cap (s : List ℕ) := s.toFinset.sup id
def narrow (n : ℕ) (a : ℕ) : Fin (n+1) := ⟨a % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem narrow_val (n : ℕ) : Function.LeftInverse (narrow n) Fin.val := by
  intro i
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem in_cap {s : List ℕ} {a : ℕ} (ha : a ∈ s) : (narrow (cap s) a).val = a := by
  have e : a ≤ cap s := Finset.le_sup (f:=id) (List.mem_toFinset.mpr ha)
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le e)

def restricted (s : List ℕ) := s.map (narrow (cap s))
def bounded (s : List (ℕ × ℕ)) := s.map (Prod.map id (narrow (cap (s.map Prod.snd))))

theorem recover_cells (s : List ℕ) : (restricted s).map Fin.val = s := by
  rw [restricted,map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_inj_left.mpr (fun _ h => in_cap h)

theorem recover_pairs (s : List (ℕ × ℕ)) : (bounded s).map (Prod.map id Fin.val) = s := by
  rw [bounded,map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_inj_left.mpr fun p h =>
    Prod.ext rfl (in_cap (mem_map_of_mem (f:=Prod.snd) h))

theorem same_old (s : List (ℕ × ℕ)) : (bounded s).map Prod.fst = s.map Prod.fst := by
  rw [bounded,map_map]
  rfl

inductive Mode where
  | runs | colex | auto

def ordinary (kind : Mode) (s : List ℕ) (n : ℕ) : Book ℕ :=
  liftBook Fin.val (narrow (cap s)) (match kind with
    | .runs => runs (restricted s) n
    | .colex => colex (restricted s) n
    | .auto => automatic (restricted s) n)

theorem ordinary_exact (kind : Mode) (s : List ℕ) (n : ℕ)
    (ok : kind = .colex → s ≠ [] ∧ s.Nodup) :
    Exact (ordinary kind s n) (Feasible s n) := by
  have e : Image Fin.val (Feasible (restricted s) n) = Feasible s n := by
    funext y
    apply propext
    rw [feasible_image,recover_cells]
  unfold ordinary
  rw [← e]
  apply lift_exact (narrow_val _)
  cases kind with
  | runs => exact runs_exact _ _
  | auto => exact auto_exact _ _
  | colex =>
    obtain ⟨ne,h⟩ := ok rfl
    apply colex_exact
    · simpa [restricted] using ne
    · have d : ((restricted s).map Fin.val).Nodup := by rwa [recover_cells]
      exact d.of_map _

def conditionalBook (blocks : Bool) (s : List (ℕ × ℕ)) (x : List ℕ) : Book ℕ :=
  liftBook Fin.val (narrow (cap (s.map Prod.snd)))
    (if blocks then anchors (bounded s) x else weighted (bounded s) x)

theorem conditional_exact (blocks : Bool) (s : List (ℕ × ℕ)) (x : List ℕ)
    (ok : blocks = true → Connected s ∧ Legal s x) :
    Exact (conditionalBook blocks s x) (Compat s x) := by
  have e : Image Fin.val (Compat (bounded s) x) = Compat s x := by
    funext y
    apply propext
    rw [compat_image (narrow_val _),recover_pairs]
  rw [conditionalBook,← e]
  apply lift_exact (narrow_val _)
  split
  · rename_i h
    obtain ⟨hc,hl⟩ := ok h
    apply anchors_exact
    · rwa [Connected,same_old]
    · rwa [Legal,same_old]
  · exact weighted_exact _ _

def ordinaryPermutation (s : List ℕ) (n : ℕ) :
    Fin (ordinary .auto s n).states ≃ Fin (ordinary .runs s n).states :=
  permutation (ordinary_exact .auto _ _ (by simp)) (ordinary_exact .runs _ _ (by simp))

def conditionalPermutation (s : List (ℕ × ℕ)) (x : List ℕ) (ok : Connected s ∧ Legal s x) :
    Fin (conditionalBook true s x).states ≃ Fin (conditionalBook false s x).states :=
  permutation (conditional_exact true _ _ (fun _ => ok)) (conditional_exact false _ _ (by simp))

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.ordinary_exact
#print axioms SSM.OrderedWorkload.Wire.conditional_exact
#print axioms SSM.OrderedWorkload.Wire.ordinaryPermutation
#print axioms SSM.OrderedWorkload.Wire.conditionalPermutation
