import PolynomialComputable
import PolynomialCircuit

/-! Uniform reductions on finite codes with unbounded input dimensions.
The external negative answer to H10 over the rationals is a hypothesis
only in the final corollary. The equivalence itself is unconditional. -/
namespace SSM.Effective
open Primrec

theorem program_prim : Primrec program := by
  have vars : Primrec (fun t : Term => t.2.2.map (fun i => (1,i,0) : ℕ → ℕ × ℕ × ℕ)) :=
    list_map (snd.comp snd) ((const 1).pair (snd.pair (const 0))).to₂
  have tp : Primrec termProgram := consPR (const (0,0,0))
    (joinPR vars (consPR ((const 2).pair (fst.pair (fst.comp snd))) (const [])))
  exact list_flatMap Primrec.id (tp.comp snd).to₂

theorem slot_prim (tag : ℕ) : Primrec (slot tag) :=
  Primrec.encode.comp ((const tag).pair Primrec.id)

theorem emit_prim : Primrec₂ emit := by
  let T := (ℕ × ℕ × ℕ) × ℕ
  have a : Primrec (fun t : T => acc t.2) := (slot_prim 2).comp snd
  have b : Primrec (fun t : T => tmp t.2) := (slot_prim 3).comp snd
  have a' : Primrec (fun t : T => acc (t.2+1)) := (slot_prim 2).comp (succ.comp snd)
  have b' : Primrec (fun t : T => tmp (t.2+1)) := (slot_prim 3).comp (succ.comp snd)
  have i : Primrec (fun t : T => input t.1.2.1) := (slot_prim 1).comp (fst.comp (snd.comp fst))
  have copy := (const 1).pair (a.pair ((const zero).pair a'))
  have add := (const 1).pair (a.pair (b.pair a'))
  have mul := (const 2).pair (b.pair (i.pair b'))
  have zeroTmp := (const 0).pair (b'.pair (const ((0,0) : ℕ × ℕ)))
  have num := (const 0).pair (b'.pair (snd.comp fst))
  exact Primrec.ite (Primrec.eq.comp (fst.comp fst) (const 0))
    (consPR add (consPR zeroTmp (const [])))
    (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const 1))
      (consPR copy (consPR mul (const []))) (consPR copy (consPR num (const []))))

def builder (i : ℕ × ℕ × ℕ) (s : ℕ × SystemCode) : ℕ × SystemCode :=
  (s.1+1,emit i s.1 ++ s.2)

theorem builder_prim : Primrec₂ builder :=
  (succ.comp (fst.comp snd)).pair
    (joinPR (emit_prim.comp fst (fst.comp snd)) (snd.comp snd))

theorem builder_eq (w : Program) :
    w.foldr builder (0,body []) = (w.length,body w) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons,ih]; rfl

theorem circuit_prim : Primrec circuit := by
  have build : Primrec (fun w : Program => w.foldr builder (0,body [])) :=
    list_foldr Primrec.id (const (0,body [])) (Primrec.comp builder_prim snd).to₂
  have hb : Primrec body := (snd.comp build).of_eq fun w => congrArg Prod.snd (builder_eq w)
  have hf : Primrec initFinal := consPR (const (0,zero,0,0))
    (consPR ((const 0).pair (((slot_prim 2).comp list_length).pair (const (0,0)))) hb)
  exact hf.comp program_prim

theorem polynomial_reduction : ManyOneReducible H10Q Three :=
  ⟨forward ∘ circuit,(forward_prim.comp circuit_prim).to_comp,
    fun p => (circuit_correct p).trans (forward_correct (circuit p))⟩

/-- Proposition 14. No external arithmetic or matrix-completion premise. -/
theorem proposition14 : ManyOneEquiv Three H10Q :=
  ⟨backward_reduction,polynomial_reduction⟩

/-- Corollary 15 conditional on the indicated arithmetic premise, for
sparse integer polynomials and one fixed summary at all lengths. -/
theorem corollary15 (neg : ¬ ComputablePred H10Q) : ¬ ComputablePred Three :=
  fun h => neg (ComputablePred.computable_of_manyOneReducible polynomial_reduction h)

end SSM.Effective
#print axioms SSM.Effective.proposition14
#print axioms SSM.Effective.corollary15
