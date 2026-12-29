import Selector
import BooleanRepresentation

/-! One additional letter restores the status of every zero-only row.
On the original subalphabet, actual future equivalence is preserved
for the full partial-table profile, including infeasibility. -/
namespace SSM.BooleanTable
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests SSM.Adaptive SSM.Growth
open SSM.Selector
variable {m n k : ℕ} (P : Table m n)

def fullBit := ask (bit P) (fun i => base P (domain P i))

def inject (x : Counts n) := plug (pad P x) 0

theorem pad_base (x : Counts n) (S : Face n) :
    On (base P S) (pad P x) ↔ On S x := by
  constructor
  · intro h j hj
    exact (pad_old P x j).symm.trans (h _ (mt (old_mem P j S).mp hj))
  · intro h a ha
    rcases split_letters P a with ⟨j,rfl⟩|⟨u,rfl⟩
    · exact (pad_old P x j).trans (h _ (mt (old_mem P j S).mpr ha))
    · exact pad_mark P x u

theorem profile (x y : Counts n) :
    Future (fullBit P) (inject P x) (inject P y) ↔ readTable P x = readTable P y := by
  simp only [fullBit,inject,Selector.future,ordinary_future,pad_base]
  constructor
  · rintro ⟨vals,guards⟩
    funext i
    by_cases nz : ∃ j, row P i j ≠ 0
    · obtain ⟨j,h⟩ := nz
      obtain ⟨t,rfl⟩ := covers P h
      exact vals t
    · push_neg at nz
      by_cases hx : On (domain P i) x
      · simp [table_value,hx,(guards i).mp hx,score,form,nz]
      · simp [table_value,hx,mt (guards i).mpr hx]
  · intro h
    refine ⟨fun t => congrFun h _,?_⟩
    intro i
    have e := congrFun h i
    rw [table_value,table_value] at e
    by_cases hx : On (domain P i) x <;>
      by_cases hy : On (domain P i) y <;> simp [hx,hy] at e ⊢

theorem full_future (x y : Counts n) :
    Future (fullBit P) (inject P x) (inject P y) ↔ Future (readTable P) x y := by
  rw [profile]
  exact ⟨table_future P,fun h => by simpa using h 0⟩

theorem full_degree : degree (fullBit P) = q P :=
  (same_degree (bit P) (fun i => base P (domain P i))).trans (degree_eq P)

def fullLift (A : Counter n k) : Counter (size P + 1) k :=
  (raiseMap P A).comp Selector.drop

def fullRestrict (B : Counter (size P + 1) k) : Counter n k :=
  restrictMap P (B.comp addZero)

theorem forget (A : Counter n k) : (fullLift P A).comp addZero = raiseMap P A := by
  apply LinearMap.ext
  intro v
  simp only [fullLift,LinearMap.comp_apply,drop_add]

theorem full_retract (A : Counter n k) : fullRestrict P (fullLift P A) = A := by
  rw [fullRestrict,forget,retract]

theorem full_range (A : Counter n k) : LinearMap.range (fullLift P A) = LinearMap.range A := by
  have onto : LinearMap.range (Selector.drop : Counter (size P+1) (size P)) = ⊤ :=
    LinearMap.range_eq_top.mpr (fun v => ⟨addZero v,drop_add v⟩)
  rw [fullLift,LinearMap.range_comp_of_range_eq_top _ onto,same_range]

theorem full_lift_iff (A : Counter n k) :
    Online (fullBit P) (fullLift P A) ↔ Online (readTable P) A := by
  rw [fullBit,Selector.online,forget,lift_iff]

theorem full_restrict (B : Counter (size P+1) k) (ok : Online (fullBit P) B) :
    Online (readTable P) (fullRestrict P B) :=
  restrict_online P _ ((Selector.online _ _ _).mp ok)

theorem full_width (k : ℕ) :
    (∃ B : Counter (size P+1) k, Online (fullBit P) B) ↔ CompletionRankLE P k := by
  rw [← table_width]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨_,full_restrict P B h⟩
  · rintro ⟨A,h⟩
    exact ⟨_,(full_lift_iff P A).mpr h⟩

theorem full_least (r : ℕ) : LeastRank (compile (fullBit P)) r ↔ LeastRank P r := by
  have e (k : ℕ) := (width_iff_completion (fullBit P) k).symm.trans (full_width P k)
  simp only [LeastRank,e]

end SSM.BooleanTable
#print axioms SSM.BooleanTable.full_future
#print axioms SSM.BooleanTable.full_degree
#print axioms SSM.BooleanTable.full_lift_iff
#print axioms SSM.BooleanTable.full_least
