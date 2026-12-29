import GateProof

/-! Primitive recursion certificates for the forward list compiler. -/
namespace SSM.Effective
open Primrec

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem consPR {x : α → β} {l : α → List β} (hx : Primrec x) (hl : Primrec l) :
    Primrec (fun a => x a :: l a) := list_cons.comp hx hl

theorem joinPR {l r : α → List β} (hl : Primrec l) (hr : Primrec r) :
    Primrec (fun a => l a ++ r a) := list_append.comp hl hr

theorem var_prim : Primrec variableCells := by
  unfold variableCells ax leftC rightC sumC mulC diagR zeroR oneR
  repeat' first | exact Primrec.id | apply Primrec.const | apply consPR | apply Primrec.pair

theorem gate_prim : Primrec gateCells := by
  have a : Primrec fun g : Gate => g.2.1 := fst.comp snd
  have b : Primrec fun g : Gate => g.2.2.1 := fst.comp (snd.comp snd)
  have c : Primrec fun g : Gate => g.2.2.2 := snd.comp (snd.comp snd)
  have mk (t : ℕ) (x y z : Gate → ℕ) (hx : Primrec x) (hy : Primrec y)
      (hz : Primrec z) : Primrec (fun g => (t,x g,y g,z g)) :=
    (const t).pair (hx.pair (hy.pair hz))
  have k := mk 5 _ _ _ a b c
  have p := mk 4 _ _ _ a b (const 0)
  have q := mk 4 _ _ _ a c (const 0)
  have l := mk 7 _ _ _ a (const 0) (const 0)
  have r := mk 8 _ _ _ b (const 0) (const 0)
  have t := mk 8 _ _ _ c (const 0) (const 0)
  have s := mk 9 _ _ _ c (const 0) (const 0)
  have m := mk 10 _ _ _ b (const 0) (const 0)
  have cn : Primrec (fun g : Gate => constCells g.2.1 g.2.2.1 g.2.2.2) :=
    consPR (k.pair ((const (ax 0)).pair (b.pair (c.pair (const 0)))))
      (consPR (k.pair (const (ax 2,pq))) (consPR (k.pair (l.pair (const zq))) (const [])))
  have ad : Primrec (fun g : Gate => opCells g.2.1 g.2.2.1 (sumC g.2.2.2)) :=
    consPR (p.pair (const (ax 2,pq))) (consPR (p.pair (l.pair (const zq)))
      (consPR (p.pair (r.pair (const zq))) (consPR (p.pair (s.pair (const zq))) (const []))))
  have mu : Primrec (fun g : Gate => opCells g.2.1 g.2.2.2 (mulC g.2.2.1)) :=
    consPR (q.pair (const (ax 2,pq))) (consPR (q.pair (l.pair (const zq)))
      (consPR (q.pair (t.pair (const zq))) (consPR (q.pair (m.pair (const zq))) (const []))))
  exact joinPR (joinPR (joinPR (var_prim.comp a) (var_prim.comp b)) (var_prim.comp c))
    (Primrec.ite (Primrec.eq.comp fst (const 0)) cn
      (Primrec.ite (Primrec.eq.comp fst (const 1)) ad mu))

theorem forward_prim : Primrec forward :=
  joinPR (const frame) (list_flatMap Primrec.id (gate_prim.comp snd).to₂)

theorem forward_reduction : ManyOneReducible Soluble Three :=
  ⟨forward,forward_prim.to_comp,forward_correct⟩

theorem corollary15_gates (neg : ¬ ComputablePred Soluble) : ¬ ComputablePred Three :=
  fun h => neg (ComputablePred.computable_of_manyOneReducible forward_reduction h)

end SSM.Effective
#print axioms SSM.Effective.forward_reduction
#print axioms SSM.Effective.corollary15_gates
