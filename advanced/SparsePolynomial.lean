import EffectiveTables

/-! Integer polynomials in sparse expanded form. A monomial contains a
signed coefficient written as the difference of two naturals and a list
of variable indices. Repeated indices denote powers. -/
namespace SSM.Effective
open Primrec

abbrev Term := ℕ × ℕ × List ℕ
abbrev PolynomialCode := List Term

def monomialVal (x : ℕ → ℚ) (t : Term) : ℚ :=
  ((t.1 : ℚ) - t.2.1) * (t.2.2.map x).prod

def value (x : ℕ → ℚ) (p : PolynomialCode) : ℚ := (p.map (monomialVal x)).sum
def H10Q (p : PolynomialCode) : Prop := ∃ x, value x p = 0

def timesTerm (s t : Term) : Term :=
  (s.1 * t.1 + s.2.1 * t.2.1, s.1 * t.2.1 + s.2.1 * t.1, s.2.2 ++ t.2.2)
def square (p : PolynomialCode) : PolynomialCode := p.flatMap (fun s => p.map (timesTerm s))

theorem times_val (x : ℕ → ℚ) (s t : Term) :
    monomialVal x (timesTerm s t) = monomialVal x s * monomialVal x t := by
  simp [monomialVal,timesTerm]
  ring

theorem value_append (x : ℕ → ℚ) (a b : PolynomialCode) :
    value x (a ++ b) = value x a + value x b := by simp [value]

theorem square_val (x : ℕ → ℚ) (p : PolynomialCode) : value x (square p) = value x p ^ 2 := by
  have h (s : Term) : value x (p.map (timesTerm s)) = monomialVal x s * value x p := by
    induction p with
    | nil => simp [value]
    | cons t p ih =>
      simp only [value,List.map_cons,List.sum_cons,times_val,mul_add] at *
      rw [ih]
  have g (q : PolynomialCode) :
      value x (q.flatMap fun s => p.map (timesTerm s)) = value x q * value x p := by
    induction q with
    | nil => simp [value]
    | cons t q ih =>
      rw [List.flatMap_cons,value_append,h,ih,← add_mul]
      rfl
  exact (g p).trans (sq _).symm

abbrev Name3 := ℕ × Key × ℕ

def variableID (j : ℕ) (r : Key) (i : ℕ) : ℕ := Encodable.encode ((j,r,i) : Name3)
def component (e : Cell) (i : ℕ) : Term :=
  (e.2.2.2.2 + 1,0,[variableID 0 e.1 i, variableID 1 e.2.1 i])

def errorPoly (e : Cell) : PolynomialCode :=
  [component e 0,component e 1,component e 2,(e.2.2.2.1,e.2.2.1,[])]

def backward (s : Sparse) : PolynomialCode := s.flatMap (fun e => square (errorPoly e))
def pick (x : ℕ → ℚ) (j : ℕ) (r : Key) : Triple := fun i => x (variableID j r i.val)

theorem error_zero (x : ℕ → ℚ) (e : Cell) :
    value x (errorPoly e) = 0 ↔ Fits (pick x 0) (pick x 1) e := by
  unfold Fits qval
  rw [eq_div_iff (by positivity)]
  simp [value,errorPoly,monomialVal,component,dot,pick]
  constructor <;> intro h <;> linarith

theorem backward_nonneg (x : ℕ → ℚ) (s : Sparse) : 0 ≤ value x (backward s) := by
  induction s with
  | nil => simp [backward,value]
  | cons e s ih =>
    change 0 ≤ value x (square (errorPoly e) ++ backward s)
    rw [value_append,square_val]
    exact add_nonneg (sq_nonneg _) ih

theorem backward_zero (x : ℕ → ℚ) (s : Sparse) :
    value x (backward s) = 0 ↔ ∀ e ∈ s, Fits (pick x 0) (pick x 1) e := by
  induction s with
  | nil => simp [backward,value]
  | cons e s ih =>
    change value x (square (errorPoly e) ++ backward s) = 0 ↔ _
    rw [value_append,square_val,List.forall_mem_cons,← ih,← error_zero]
    have h := backward_nonneg x s
    constructor
    · intro he
      exact ⟨by nlinarith,by nlinarith⟩
    · rintro ⟨ha,hb⟩
      simp [ha,hb]

theorem backward_correct (s : Sparse) : Three s ↔ H10Q (backward s) := by
  rw [three_iff]
  constructor
  · rintro ⟨u,v,h⟩
    let z : Name3 → ℚ := fun a => if hi : a.2.2 < 3 then
      (if a.1 = 0 then u else v) a.2.1 ⟨a.2.2,hi⟩ else 0
    let x := Function.extend Encodable.encode z (fun _ => 0)
    have step (a : Name3) : x (Encodable.encode a) = z a :=
      Encodable.encode_injective.extend_apply z _ a
    have hu : pick x 0 = u := by funext k i; unfold pick variableID; rw [step]; simp [z,i.isLt]
    have hv : pick x 1 = v := by funext k i; unfold pick variableID; rw [step]; simp [z,i.isLt]
    exact ⟨x,(backward_zero _ _).mpr (by rw [hu,hv]; exact h)⟩
  · rintro ⟨x,h⟩
    exact ⟨_,_,(backward_zero _ _).mp h⟩

end SSM.Effective
