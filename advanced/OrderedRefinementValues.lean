import OrderedRefinementRead

/-! Transfer from distinguishable cells to a concrete ordered value domain.
Every cell is inhabited, but an individual column can skip any of them. -/
namespace SSM.OrderedRefinement.Plan
open SSM.OrderedWorkload
variable {n g : ℕ} {K V : Type} [LinearOrder V] (p : Plan n g)

/-- An interpretation includes the actual comparisons, with one law for the
old cuts (including the final sentinel) and the inserted cuts together. -/
structure Model (V : Type) [LinearOrder V] where
  pass : p.Cell → V → Bool
  classify : V → p.Cell
  mono : Monotone classify
  full : Function.Surjective classify
  law : ∀ c v, pass c v = true ↔ classify v ≤ c

namespace Model
variable {p : Plan n g} (d : p.Model V) (key : Fin n → K)

def oldCount (x : Snapshot V n) (j : Fin g) :=
  (Finset.univ.filter (fun i => d.pass (p.anchor j) (x.val i) = true)).card

abbrev Raw := {x : Snapshot V n // ∀ j, d.oldCount x j = p.hi j}

def project (x : Snapshot V n) : p.Column := ⟨d.classify ∘ x.val,d.mono.comp x.property⟩

theorem old_project (x : Snapshot V n) (j : Fin g) :
    p.count (d.project x) (p.anchor j) = d.oldCount x j := by
  simp only [count,passing,project,Function.comp_apply,oldCount,d.law]

def abstract (x : d.Raw) : p.Input :=
  ⟨d.project x.val,fun j => (d.old_project _ _).trans (x.property j)⟩

theorem abstract_onto : Function.Surjective d.abstract := by
  intro y
  obtain ⟨rep,inv⟩ := d.full.hasRightInverse
  have hr : Monotone rep := by
    intro a b h
    rcases h.eq_or_lt with e|l
    · exact (congrArg rep e).le
    · exact le_of_not_gt fun g => (not_le_of_gt l)
        (by simpa only [inv a,inv b] using d.mono (le_of_lt g))
  let x : Snapshot V n := ⟨rep ∘ y.val.val,hr.comp y.val.property⟩
  have hx : d.project x = y.val := Subtype.ext (funext fun i => inv (y.val.val i))
  have admissible : ∀ j, d.oldCount x j = p.hi j := by
    intro j
    rw [← d.old_project,hx,y.property]
  exact ⟨⟨x,admissible⟩,Subtype.ext hx⟩

def answer (x : d.Raw) (q : p.Query) : List K :=
  ((List.finRange n).filter (fun i => d.pass (p.cut q) (x.val.val i))).map key

theorem answer_project (x : d.Raw) : d.answer key x = p.answer key (d.abstract x) := by
  funext q
  unfold answer Plan.answer
  congr 1
  apply List.filter_congr
  intro i _
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact d.law _ _

def encode (x : d.Raw) : Fin p.states := p.inputCodec (d.abstract x)

theorem read_encode (x : d.Raw) : p.readCode key (d.encode x) = d.answer key x :=
  (p.read_encode key (d.abstract x)).trans (d.answer_project key x).symm

def Represents (S : Type) : Prop :=
  ∃ (save : d.Raw → S) (restore : S → List p.Query → List (List K)),
    ∀ x queries, restore (save x) queries = queries.map (d.answer key x)

theorem represents_iff (S : Type) [Fintype S] :
    d.Represents key S ↔ p.states ≤ Fintype.card S := by
  rw [← p.represents_iff key]
  constructor
  · rintro ⟨save,restore,ok⟩
    obtain ⟨rep,inv⟩ := d.abstract_onto.hasRightInverse
    refine ⟨save ∘ rep,restore,?_⟩
    intro y queries
    rw [Function.comp_apply,ok,d.answer_project,inv y]
  · rintro ⟨save,restore,ok⟩
    refine ⟨save ∘ d.abstract,restore,?_⟩
    intro x queries
    rw [Function.comp_apply,ok,d.answer_project]

theorem fixed_bits_iff (k : ℕ) :
    d.Represents key (Fin k → Bool) ↔ Nat.clog 2 p.states ≤ k := by
  rw [represents_iff,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.le_pow_iff_clog_le (by decide : 1 < 2)]

end Model
end SSM.OrderedRefinement.Plan
#print axioms SSM.OrderedRefinement.Plan.Model.abstract_onto
#print axioms SSM.OrderedRefinement.Plan.Model.read_encode
#print axioms SSM.OrderedRefinement.Plan.Model.represents_iff
#print axioms SSM.OrderedRefinement.Plan.Model.fixed_bits_iff
