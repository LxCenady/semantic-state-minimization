import OrderedWorkloadThresholds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-! Exact fixed-length memory for a sorted snapshot with read-only threshold queries.
Only the public key list, predicate family and query sequence are decoder inputs
besides the stored symbol. There is no data-changing continuation. -/
namespace SSM.OrderedWorkload.Tests

variable {m n : ℕ} {V K : Type} [LinearOrder V] (q : Tests V m) (key : Fin n → K)

def transcript (x : Snapshot V n) (queries : List (Fin m)) : List (List K) :=
  queries.map (q.answer key x)

def Same (x y : Snapshot V n) : Prop := ∀ queries,
  q.transcript key x queries = q.transcript key y queries

theorem same_iff_answers (x y : Snapshot V n) :
    q.Same key x y ↔ q.answer key x = q.answer key y := by
  constructor
  · intro h
    funext i
    simpa [transcript] using h [i]
  · intro h queries
    simp only [transcript,h]

theorem same_iff_boundaries (x y : Snapshot V n) :
    q.Same key x y ↔ q.boundaries x = q.boundaries y := by
  rw [same_iff_answers]
  constructor
  · intro h
    apply Chain.ext
    funext i
    rw [← q.answer_length key x i,← q.answer_length key y i,h]
  · intro h
    funext i
    rw [answer_output,answer_output,h]

theorem same_iff_levels (x y : Snapshot V n) :
    q.Same key x y ↔ q.levels x = q.levels y := by
  rw [same_iff_boundaries]
  exact (Chain.transpose m n).injective.eq_iff

/-- A reader may use every previous result to choose the next query or stop. -/
def interact (read : Fin m → List K) (policy : List (List K) → Option (Fin m)) :
    ℕ → List (List K) → List (List K)
  | 0, history => history
  | fuel+1, history =>
    match policy history with
    | none => history
    | some i => interact read policy fuel (history ++ [read i])

theorem same_iff_adaptive (x y : Snapshot V n) :
    q.Same key x y ↔ ∀ policy fuel,
      interact (q.answer key x) policy fuel [] = interact (q.answer key y) policy fuel [] := by
  rw [same_iff_answers]
  constructor
  · intro h
    rw [h]
    exact fun _ _ => rfl
  · intro h
    funext i
    simpa [interact] using h (fun _ => some i) 1

abbrev Symbol (n m : ℕ) := Fin ((n+m).choose m)

def encode (x : Snapshot V n) : Symbol n m := (q.boundaries x).code

def readCode (key : Fin n → K) (r : Symbol n m) : Fin m → List K :=
  output key ((Chain.colex n m).symm r)

theorem read_encode (x : Snapshot V n) :
    readCode key (q.encode x) = q.answer key x := by
  change output key ((Chain.colex n m).symm (Chain.colex n m (q.boundaries x))) = _
  rw [Equiv.symm_apply_apply]
  exact funext fun i => (q.answer_output key x i).symm

theorem same_iff_encode (x y : Snapshot V n) :
    q.Same key x y ↔ q.encode x = q.encode y := by
  rw [same_iff_boundaries]
  exact (Chain.colex n m).injective.eq_iff.symm

theorem encode_onto (full : q.Full) : Function.Surjective (q.encode (n:=n)) :=
  (Chain.colex n m).surjective.comp (q.boundaries_onto full)

/-- A decoder can see the whole read sequence, even when proving the lower bound. -/
def Represents (S : Type) : Prop :=
  ∃ (save : Snapshot V n → S) (restore : S → List (Fin m) → List (List K)),
    ∀ x queries, restore (save x) queries = q.transcript key x queries

theorem represents_symbol : q.Represents key (Symbol n m) := by
  refine ⟨q.encode,fun r queries => queries.map (readCode key r),?_⟩
  intro x queries
  exact congrArg (fun f => queries.map f) (q.read_encode key x)

theorem represents_iff (full : q.Full) (S : Type) [Fintype S] :
    q.Represents key S ↔ (n+m).choose m ≤ Fintype.card S := by
  constructor
  · rintro ⟨save,restore,ok⟩
    obtain ⟨rep,inv⟩ := (q.encode_onto (n:=n) full).hasRightInverse
    have inj : Function.Injective (save ∘ rep) := by
      intro a b eq
      have h : q.Same key (rep a) (rep b) := by
        intro queries
        rw [← ok,← ok,show save (rep a) = save (rep b) from eq]
      exact (inv a).symm.trans (((q.same_iff_encode key _ _).mp h).trans (inv b))
    simpa [Symbol] using Fintype.card_le_of_injective _ inj
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Symbol n m) ≤ Fintype.card S by simpa [Symbol] using h)
    obtain ⟨save,restore,ok⟩ := q.represents_symbol key
    refine ⟨e ∘ save,Function.extend e restore (fun _ _ => []),?_⟩
    intro x queries
    rw [Function.comp_apply,e.injective.extend_apply,ok]

theorem fixed_bits_iff (full : q.Full) (k : ℕ) :
    q.Represents key (Fin k → Bool) ↔ Nat.clog 2 ((n+m).choose m) ≤ k := by
  rw [represents_iff _ _ full,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.le_pow_iff_clog_le (by decide : 1 < 2)]

end SSM.OrderedWorkload.Tests
#print axioms SSM.OrderedWorkload.Tests.same_iff_levels
#print axioms SSM.OrderedWorkload.Tests.same_iff_boundaries
#print axioms SSM.OrderedWorkload.Tests.same_iff_adaptive
#print axioms SSM.OrderedWorkload.Tests.same_iff_encode
#print axioms SSM.OrderedWorkload.Tests.read_encode
#print axioms SSM.OrderedWorkload.Tests.represents_iff
#print axioms SSM.OrderedWorkload.Tests.fixed_bits_iff
