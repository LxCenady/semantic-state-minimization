import SparsePolynomial
import GatesComputable

namespace SSM.Effective
open Primrec

theorem times_prim : Primrec₂ timesTerm := by
  have a : Primrec (fun t : Term × Term => t.1.1) := fst.comp fst
  have b : Primrec (fun t : Term × Term => t.1.2.1) := fst.comp (snd.comp fst)
  have c : Primrec (fun t : Term × Term => t.2.1) := fst.comp snd
  have d : Primrec (fun t : Term × Term => t.2.2.1) := fst.comp (snd.comp snd)
  exact (nat_add.comp (nat_mul.comp a c) (nat_mul.comp b d)).pair
    ((nat_add.comp (nat_mul.comp a d) (nat_mul.comp b c)).pair
      (joinPR (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))))

theorem square_prim : Primrec square :=
  list_flatMap Primrec.id (list_map fst (times_prim.comp (snd.comp fst) snd).to₂).to₂

theorem component_prim (i : ℕ) : Primrec fun e : Cell => component e i := by
  have num : Primrec fun e : Cell => e.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have row : Primrec fun e : Cell => variableID 0 e.1 i :=
    Primrec.encode.comp ((const 0).pair (fst.pair (const i)))
  have col : Primrec fun e : Cell => variableID 1 e.2.1 i :=
    Primrec.encode.comp ((const 1).pair ((fst.comp snd).pair (const i)))
  exact (nat_add.comp num (const 1)).pair ((const 0).pair (consPR row (consPR col (const []))))

theorem backward_prim : Primrec backward := by
  have a : Primrec fun e : Cell => e.2.2.1 := fst.comp (snd.comp snd)
  have b : Primrec fun e : Cell => e.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have err : Primrec errorPoly :=
    consPR (component_prim 0) (consPR (component_prim 1) (consPR (component_prim 2)
      (consPR (b.pair (a.pair (const ([] : List ℕ)))) (const []))))
  exact list_flatMap Primrec.id ((square_prim.comp err).comp snd).to₂

theorem backward_reduction : ManyOneReducible Three H10Q :=
  ⟨backward,backward_prim.to_comp,backward_correct⟩
end SSM.Effective
#print axioms SSM.Effective.backward_reduction
