import OrderedRefinementCells

/-! Conditional optimality when only the newly requested reads must be answered. -/
namespace SSM.OrderedRefinement.Plan
open SSM.OrderedWorkload

variable {n g : ℕ} {K : Type} (p : Plan n g) (key : Fin n → K)

abbrev Query := Σ j : Fin g, Fin (p.added j)

def cut (q : p.Query) := p.inserted q.1 q.2

def answer (x : p.Input) (q : p.Query) : List K :=
  ((List.finRange n).filter (fun i => decide (x.val.val i ≤ p.cut q))).map key

def output (e : p.Extension) (q : p.Query) : List K :=
  ((List.finRange n).take (e.boundary (p.cut q))).map key

theorem answer_output (x : p.Input) (q : p.Query) :
    p.answer key x q = p.output key (p.evaluate x) q := by
  unfold answer output
  rw [List.Nodup.take_eq_filter_mem (List.nodup_finRange n)]
  congr 1
  apply List.filter_congr
  intro i _
  rw [Bool.eq_iff_iff,List.elem_eq_mem,decide_eq_true_eq,decide_eq_true_eq,prefix_mem]
  exact (p.passes _ _ _).symm

theorem answer_length (x : p.Input) (q : p.Query) :
    (p.answer key x q).length = (p.evaluate x).boundary (p.cut q) := by
  rw [answer_output,output,List.length_map,List.length_take,List.length_finRange]
  exact min_eq_left (p.count_bound x.val _)

theorem answer_mem (inj : Function.Injective key) (x : p.Input) (q : p.Query) (i : Fin n) :
    key i ∈ p.answer key x q ↔ x.val.val i ≤ p.cut q := by
  simp [answer,inj.eq_iff]

def readCode (r : Fin p.states) := p.output key (p.codec.symm r)

theorem read_encode (x : p.Input) : p.readCode key (p.inputCodec x) = p.answer key x := by
  change p.output key (p.codec.symm (p.codec (p.evaluate x))) = _
  rw [Equiv.symm_apply_apply]
  exact funext fun q => (p.answer_output key x q).symm

theorem answer_injective : Function.Injective (p.answer key) := by
  intro x y h
  apply p.cells.injective
  apply Extension.ext
  funext c
  rcases c with ⟨j,i⟩
  induction i using Fin.lastCases with
  | last => exact ((p.evaluate x).fixed j).trans ((p.evaluate y).fixed j).symm
  | cast i =>
    let q : p.Query := ⟨j,i⟩
    exact (p.answer_length key x q).symm.trans
      ((congrArg List.length (congrFun h q)).trans (p.answer_length key y q))

def Same (x y : p.Input) : Prop :=
  ∀ queries : List p.Query, queries.map (p.answer key x) = queries.map (p.answer key y)

theorem same_iff (x y : p.Input) : p.Same key x y ↔ x = y := by
  constructor
  · intro h
    apply p.answer_injective key
    funext q
    simpa using h [q]
  · rintro rfl _
    rfl

/-- The known old vector and public plan are fixed in p. Only S is charged.
No query for an old anchor is included in the decoder's obligations. -/
def Represents (S : Type) : Prop :=
  ∃ (save : p.Input → S) (restore : S → List p.Query → List (List K)),
    ∀ x queries, restore (save x) queries = queries.map (p.answer key x)

theorem save_injective {S : Type} (save : p.Input → S)
    (restore : S → List p.Query → List (List K))
    (ok : ∀ x queries, restore (save x) queries = queries.map (p.answer key x)) :
    Function.Injective save := by
  intro x y h
  apply (p.same_iff key _ _).mp
  intro queries
  rw [← ok,← ok,h]

theorem represents_iff (S : Type) [Fintype S] :
    p.Represents key S ↔ p.states ≤ Fintype.card S := by
  constructor
  · rintro ⟨save,restore,ok⟩
    have inj := (p.save_injective key save restore ok).comp p.inputCodec.symm.injective
    simpa using Fintype.card_le_of_injective _ inj
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin p.states) ≤ Fintype.card S by simpa using h)
    let out := fun r queries => List.map (p.readCode key r) queries
    refine ⟨e ∘ p.inputCodec,Function.extend e out (fun _ _ => []),?_⟩
    intro x queries
    rw [Function.comp_apply,e.injective.extend_apply]
    exact congrArg (fun f => queries.map f) (p.read_encode key x)

theorem conditional_states (S : Type) [Fintype S] :
    p.Represents key S ↔
      (∏ j, (p.old j.succ - p.old j.castSucc + p.added j).choose (p.added j)) ≤
        Fintype.card S := p.represents_iff key S

theorem fixed_bits_iff (k : ℕ) :
    p.Represents key (Fin k → Bool) ↔ Nat.clog 2 p.states ≤ k := by
  rw [represents_iff,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.le_pow_iff_clog_le (by decide : 1 < 2)]

end SSM.OrderedRefinement.Plan
#print axioms SSM.OrderedRefinement.Plan.read_encode
#print axioms SSM.OrderedRefinement.Plan.answer_mem
#print axioms SSM.OrderedRefinement.Plan.same_iff
#print axioms SSM.OrderedRefinement.Plan.conditional_states
#print axioms SSM.OrderedRefinement.Plan.fixed_bits_iff
