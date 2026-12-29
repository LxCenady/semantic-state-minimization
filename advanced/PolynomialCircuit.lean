import GatesComputable
import SparsePolynomial

/-! A two-register evaluator for sparse integer polynomials. Convert its
successive states to a system of existential arithmetic gates. Slot zero
is constant zero. External variables have their own disjoint slots. -/
namespace SSM.Effective

abbrev Program := List (ℕ × ℕ × ℕ)
def termProgram (t : Term) : Program :=
  (0,0,0) :: (t.2.2.map (fun i => (1,i,0)) ++ [(2,t.1,t.2.1)])
def program (p : PolynomialCode) : Program := p.flatMap termProgram

def advance (x : Valuation) (i : ℕ × ℕ × ℕ) (s : ℚ × ℚ) : ℚ × ℚ :=
  if i.1 = 0 then (s.1+s.2,0) else if i.1 = 1 then (s.1,s.2*x i.2.1)
  else (s.1,(i.2.1:ℚ)-i.2.2)

def perform (x : Valuation) (w : Program) := w.foldr (advance x) (0,0)

theorem term_run (x : Valuation) (t : Term) (a : ℚ × ℚ) :
    (termProgram t).foldr (advance x) a = (a.1+monomialVal x t,0) := by
  have loop (l : List ℕ) (v : ℚ) :
      (l.map (fun i => (1,i,0))).foldr (advance x) (a.1,v) =
      (a.1,v*(l.map x).prod) := by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons,List.foldr_cons,ih]
      simp [advance]
      ring
  unfold termProgram
  rw [List.foldr_cons,List.foldr_append,List.foldr_cons,List.foldr_nil]
  change advance x (0,0,0)
    ((t.2.2.map (fun i => (1,i,0))).foldr (advance x) (a.1,(t.1:ℚ)-t.2.1)) = _
  rw [loop]
  rfl

theorem run_correct (x : Valuation) (p : PolynomialCode) :
    perform x (program p) = (value x p,0) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change (termProgram t ++ program p).foldr (advance x) _ = _
    rw [List.foldr_append,term_run]
    unfold perform at ih
    rw [ih]
    simp [value,add_comm]

def slot (tag i : ℕ) : ℕ := Encodable.encode (tag,i)
def zero : ℕ := slot 0 0
def input (i : ℕ) := slot 1 i
def acc (i : ℕ) := slot 2 i
def tmp (i : ℕ) := slot 3 i
def peek (y : Valuation) (k : ℕ) : ℚ × ℚ := (y (acc k), y (tmp k))
def extVals (y : Valuation) : Valuation := fun i => y (input i)

def emit (i : ℕ × ℕ × ℕ) (k : ℕ) : SystemCode :=
  if i.1 = 0 then [(1,acc k,tmp k,acc (k+1)),(0,tmp (k+1),0,0)]
  else if i.1 = 1 then [(1,acc k,zero,acc (k+1)),(2,tmp k,input i.2.1,tmp (k+1))]
  else [(1,acc k,zero,acc (k+1)),(0,tmp (k+1),i.2.1,i.2.2)]

def body : Program → SystemCode
  | [] => [(0,acc 0,0,0),(0,tmp 0,0,0)]
  | i :: w => emit i w.length ++ body w

def initFinal (w : Program) : SystemCode := (0,zero,0,0) :: (0,acc w.length,0,0) :: body w

def Accept (y : Valuation) (g : SystemCode) := ∀ e ∈ g, Holds y e

theorem accept_append (y : Valuation) (p q : SystemCode) :
    Accept y (p ++ q) ↔ Accept y p ∧ Accept y q := by
  simp only [Accept,List.mem_append]
  constructor
  · exact fun h => ⟨fun g hg => h g (.inl hg),fun g hg => h g (.inr hg)⟩
  · exact fun h g hg => hg.elim (h.1 g) (h.2 g)

theorem emit_correct (y : Valuation) (hz : y zero = 0) (i : ℕ × ℕ × ℕ) (k : ℕ) :
    Accept y (emit i k) ↔ peek y (k+1) = advance (extVals y) i (peek y k) := by
  unfold emit advance
  split_ifs <;> simp only [Accept,List.forall_mem_cons] <;>
    simp [Holds,peek,Prod.ext_iff,extVals,hz,eq_comm]

theorem observe (y : Valuation) (hz : y zero = 0) (w : Program) (h : Accept y (body w)) :
    peek y w.length = perform (extVals y) w := by
  induction w with
  | nil =>
    simp [Accept,Holds,body] at h
    exact Prod.ext h.1 h.2
  | cons i w ih =>
    rw [body,accept_append,emit_correct _ hz] at h
    rw [List.length_cons,h.1,ih h.2]
    rfl

def Realizes (y : Valuation) (w : Program) :=
  ∀ k ≤ w.length, peek y k = perform (extVals y) (w.drop (w.length-k))

theorem realize_body (y : Valuation) (hz : y zero = 0) (w : Program)
    (r : Realizes y w) : Accept y (body w) := by
  induction w with
  | nil =>
    have h := r 0 le_rfl
    simp [Accept,Holds,body]
    exact Prod.mk.inj h
  | cons i w ih =>
    rw [body,accept_append,emit_correct _ hz]
    have tail : Realizes y w := by
      intro k hk
      rw [r k (by simp; omega),List.length_cons,show w.length+1-k = w.length-k+1 by omega,
        List.drop_succ_cons]
    refine ⟨?_,ih tail⟩
    have old := tail w.length le_rfl
    have new := r _ le_rfl
    simp only [Nat.sub_self,List.drop_zero,List.length_cons] at old new
    rw [old,new]
    rfl

def circuit (p : PolynomialCode) : SystemCode := initFinal (program p)

theorem circuit_correct (p : PolynomialCode) : H10Q p ↔ Soluble (circuit p) := by
  constructor
  · rintro ⟨x,h⟩
    let w := program p
    let s (k : ℕ) := perform x (w.drop (w.length-k))
    let z : ℕ × ℕ → ℚ := fun a =>
      if a.1 = 0 then 0 else if a.1 = 1 then x a.2 else
      if a.1 = 2 then (s a.2).1 else (s a.2).2
    let y := Function.extend Encodable.encode z (fun _ => 0)
    have slot_eq (i k) : y (slot i k) = z (i,k) := Encodable.encode_injective.extend_apply z _ _
    have hz : y zero = 0 := slot_eq 0 0
    have ex : extVals y = x := funext (fun i => slot_eq 1 i)
    have r : Realizes y w := by
      intro k _
      rw [ex]
      exact Prod.ext (slot_eq 2 k) (slot_eq 3 k)
    have last := r _ le_rfl
    rw [Nat.sub_self,List.drop_zero,ex] at last
    have hf : y (acc w.length) = 0 :=
      (congrArg Prod.fst (last.trans (run_correct x p))).trans h
    refine ⟨y,?_⟩
    change Accept y (initFinal w)
    simpa [Accept,initFinal,Holds,hz,hf] using realize_body y hz w r
  · rintro ⟨y,h⟩
    change Accept y (initFinal (program p)) at h
    have hh : y zero = 0 ∧ y (acc (program p).length) = 0 ∧ Accept y (body (program p)) := by
      simpa [Accept,initFinal,Holds] using h
    have eq := (observe y hh.1 _ hh.2.2).trans (run_correct _ p)
    exact ⟨extVals y,(congrArg Prod.fst eq).symm.trans hh.2.1⟩

end SSM.Effective
