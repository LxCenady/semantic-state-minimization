import OrderedConditionalModel

/-! Exact conditional label and bit budgets with free access to the old
answers. The restoration algorithm uses the public keys and test pattern,
the saved answer and a rank. It does not use the hidden operand column. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {V K : Type} [LinearOrder V] {r m p n : ℕ}
variable (q : Workload V r m) (d : Workload V r p) (key : Fin n → K)

def fromKeys [DecidableEq K] (saved : Fin m → List K) :=
  ofFn (fun j : Fin n => fun i => decide (key j ∈ saved i))

theorem fromKeys_answer [DecidableEq K] (inj : Function.Injective key) (x : Snapshot V n) :
    fromKeys key (q.answer key x) = q.word x := by
  apply congrArg ofFn
  funext j i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact q.answer_mem key inj x i j

def readCode [DecidableEq K] (saved : Fin m → List K) (c : ℕ) (i : Fin p) : List K :=
  let y := unrank (plan (fromKeys key saved)) (pattern q d) c
  ((List.finRange n).filter (fun j => (y[j.val]?.map (fun a => a i)).getD false)).map key

theorem read_encode [DecidableEq K] (same : q.band = d.band) (inj : Function.Injective key)
    (x : Snapshot V n) (z : Fixed q x) :
    readCode q d key (q.answer key x) (encode q d same x z).val = d.answer key z.val := by
  funext i
  simp only [readCode,fromKeys_answer _ _ inj,recover]
  simp only [Workload.word,Workload.answer]
  congr 1
  apply List.filter_congr
  intro j _
  simp [List.getElem?_eq_getElem
    (show j.val < (List.ofFn (d.pass ∘ z.val.val)).length by simp)]

theorem same_iff_encode (same : q.band = d.band) (inj : Function.Injective key)
    (x : Snapshot V n) (w z : Fixed q x) :
    d.Same key w.val z.val ↔ encode q d same x w = encode q d same x z := by
  rw [d.same_iff_word _ inj]
  constructor
  · exact fun h => congrArg (codec _ _) (Subtype.ext h)
  · intro h
    rw [← recover q d same x w,← recover q d same x z,h]

/-- For this fixed old answer, every finite transcript of new tests
must be recoverable. There is no obligation to reproduce the old tests. -/
def Represents (x : Snapshot V n) (S : Type) : Prop :=
  ∃ (save : Fixed q x → S) (restore : S → List (Fin p) → List (List K)),
    ∀ z queries, restore (save z) queries = queries.map (d.answer key z.val)

theorem represents_iff (same : q.band = d.band) (inj : Function.Injective key)
    (x : Snapshot V n) (S : Type) [Fintype S] :
    Represents q d key x S ↔ states q d x ≤ Fintype.card S := by
  obtain ⟨rep,inv⟩ := (encode_onto q d same x).hasRightInverse
  rw [← Fintype.card_fin (states q d x)]
  constructor
  · rintro ⟨save,restore,ok⟩
    have hi : Function.Injective (save ∘ rep) := by
      intro a b eq
      have hs : d.Same key (rep a).val (rep b).val := by
        intro queries
        rw [← ok,← ok,show save (rep a) = save (rep b) from eq]
      exact (inv a).symm.trans (((same_iff_encode q d key same inj _ _ _).mp hs).trans (inv b))
    exact Fintype.card_le_of_injective _ hi
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    let out := fun a queries => List.map (d.answer key (rep a).val) queries
    refine ⟨e ∘ encode q d same x,Function.extend e out (fun _ _ => []),?_⟩
    intro z queries
    rw [Function.comp_apply,e.injective.extend_apply]
    exact (same_iff_encode q d key same inj _ _ _).mpr (inv (encode q d same x z)) queries

theorem fixed_bits_iff (same : q.band = d.band) (inj : Function.Injective key)
    (x : Snapshot V n) (k : ℕ) :
    Represents q d key x (Fin k → Bool) ↔ Nat.clog 2 (states q d x) ≤ k := by
  rw [represents_iff _ _ _ same inj,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.le_pow_iff_clog_le (by decide : 1 < 2)]

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.read_encode
#print axioms SSM.OrderedWorkload.Conditional.same_iff_encode
#print axioms SSM.OrderedWorkload.Conditional.represents_iff
#print axioms SSM.OrderedWorkload.Conditional.fixed_bits_iff
