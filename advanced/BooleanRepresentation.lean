import BooleanRanks
import DenseTables

/-! The representation theorem is semantic for arbitrary count queries.
For explicit partial tables the bit is executable. In the computability
corollaries the input codes are tables with a fixed Boolean interpretation. -/
namespace SSM.BooleanTable
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests SSM.Adaptive SSM.Growth
variable {m n k : ℕ} {Y : Type}

theorem size_bound (P : Table m n) : size P ≤ n + m := by
  unfold size
  exact Nat.add_le_add_left (by simpa using Finset.card_le_univ (live P)) _

theorem table_representation (P : Table m n) :
    degree (bit P) = q P ∧
    (∀ r, LeastRank (compile (bit P)) r ↔ LeastRank P r) ∧
    (∀ k (A : Counter n k), restrictMap P (raiseMap P A) = A ∧
      LinearMap.range (raiseMap P A) = LinearMap.range A ∧
      (Online (bit P) (raiseMap P A) ↔ Online (readTable P) A)) ∧
    (∀ k (B : Counter (size P) k), Online (bit P) B →
      Online (readTable P) (restrictMap P B)) :=
  ⟨degree_eq P,least_iff P,fun _ A => ⟨retract P A,same_range P A,lift_iff P A⟩,
    fun _ => restrict_online P⟩

variable (f : Counts n → Y)

noncomputable def model := bit (compile f)

theorem model_hidden (S : Face n) (v : Space n) (hv : On S v) :
    embed (compile f) v ∈ hidden (model f) (base (compile f) S) ↔ v ∈ hidden f S := by
  rw [model,hidden_base _ S hv,compile_hidden]

theorem model_maps (A : Counter n k) :
    (∃ B : Counter (size (compile f)) k, Online (model f) B ∧
      restrictMap (compile f) B = A) ↔ Online f A :=
  (all_maps (compile f) A).trans (preserves_every_map f A).symm

theorem representation :
    size (compile f) ≤ n + n * 2^n ∧
    degree (model f) = degree f ∧
    (∀ r, LeastRank (compile (model f)) r ↔ LeastRank (compile f) r) ∧
    (∀ k (A : Counter n k), Online (model f) (raiseMap (compile f) A) ↔ Online f A) ∧
    (∀ k (B : Counter (size (compile f)) k), Online (model f) B →
      Online f (restrictMap (compile f) B)) := by
  refine ⟨?_,degree_eq (compile f),least_iff (compile f),
    fun _ A => (lift_iff (compile f) A).trans (preserves_every_map f A).symm,
    fun _ B h => (preserves_every_map f _).mpr (restrict_online _ B h)⟩
  simpa [rows,Face,mul_comm] using size_bound (compile f)

end SSM.BooleanTable

namespace SSM.Effective
open SSM.StreamingBridge SSM.Semantic SSM.BooleanTable

def BitThree (a : Dense) : Prop :=
  ∃ B : Counter (size (readArray a)) 3, Online (bit (readArray a)) B

theorem dense_bit (a : Dense) : DenseThree a ↔ BitThree a :=
  (streaming_summary_iff_completion _ _).trans (width_iff _ _).symm

theorem bit_reduction : ManyOneReducible H10Q BitThree :=
  dense_reduction.trans ⟨id,Computable.id,dense_bit⟩

theorem bit_corollary (neg : ¬ ComputablePred H10Q) : ¬ ComputablePred BitThree :=
  fun h => neg (ComputablePred.computable_of_manyOneReducible bit_reduction h)

/-- On sparse codes this uses the existing explicit dense decoder in
both directions. The identity on codes changes the observation semantics. -/
theorem sparse_bit_equiv : ManyOneEquiv (fun s => BitThree (dense s)) H10Q := by
  have eq (s : Sparse) : Three s ↔ BitThree (dense s) :=
    (dense_correct s).trans (dense_bit (dense s))
  exact ⟨ManyOneReducible.trans (show ManyOneReducible (fun s => BitThree (dense s)) Three
    from ⟨id,Computable.id,fun s => (eq s).symm⟩) backward_reduction,
    polynomial_reduction.trans ⟨id,Computable.id,eq⟩⟩

end SSM.Effective
#print axioms SSM.BooleanTable.table_representation
#print axioms SSM.BooleanTable.representation
#print axioms SSM.Effective.bit_reduction
#print axioms SSM.Effective.bit_corollary
#print axioms SSM.Effective.sparse_bit_equiv
