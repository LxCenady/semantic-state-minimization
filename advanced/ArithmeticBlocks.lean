import EffectiveTables

/-! A direct encoding of arithmetic gates in a rational rank-three table.
The top-left identity fixes the coordinate frame up to a change of basis.
No nonvanishing assumptions on the arithmetic variables are required. -/
namespace SSM.Effective
open Matrix

abbrev Gate := ℕ × ℕ × ℕ × ℕ
abbrev SystemCode := List Gate
abbrev Valuation := ℕ → ℚ

def Holds (x : Valuation) (g : Gate) : Prop :=
  if g.1 = 0 then x g.2.1 = (g.2.2.1 : ℚ) - g.2.2.2
  else if g.1 = 1 then x g.2.1 + x g.2.2.1 = x g.2.2.2
  else x g.2.1 * x g.2.2.1 = x g.2.2.2

def Soluble (p : SystemCode) := ∃ x, ∀ g ∈ p, Holds x g

def ax (i : ℕ) : Key := (0,i,0,0)
def diagR (a : ℕ) : Key := (1,a,0,0)
def zeroR (a : ℕ) : Key := (2,a,0,0)
def oneR (a : ℕ) : Key := (3,a,0,0)
def pairR (a b : ℕ) : Key := (4,a,b,0)
def constantR (a b c : ℕ) : Key := (5,a,b,c)
def diffC : Key := (6,0,0,0)
def leftC (a : ℕ) : Key := (7,a,0,0)
def rightC (a : ℕ) : Key := (8,a,0,0)
def sumC (a : ℕ) : Key := (9,a,0,0)
def mulC (a : ℕ) : Key := (10,a,0,0)

def zq : QCode := (0,0,0)
def pq : QCode := (1,0,0)
def nq : QCode := (0,1,0)

def frame : Sparse :=
  [(ax 0,ax 0,pq),(ax 0,ax 1,zq),(ax 0,ax 2,zq),
   (ax 1,ax 0,zq),(ax 1,ax 1,pq),(ax 1,ax 2,zq),
   (ax 2,ax 0,zq),(ax 2,ax 1,zq),(ax 2,ax 2,pq),
   (ax 0,diffC,pq),(ax 1,diffC,nq),(ax 2,diffC,zq)]

def variableCells (a : ℕ) : Sparse :=
  [(ax 0,leftC a,pq),(ax 1,leftC a,zq),
   (ax 0,rightC a,zq),(ax 1,rightC a,pq),
   (diagR a,ax 2,pq),(diagR a,diffC,zq),
   (diagR a,leftC a,zq),(diagR a,rightC a,zq),
   (zeroR a,ax 1,zq),(zeroR a,ax 2,pq),(zeroR a,leftC a,zq),
   (oneR a,ax 0,pq),(oneR a,ax 2,pq),(oneR a,rightC a,zq),
   (ax 0,sumC a,pq),(ax 1,sumC a,pq),(zeroR a,sumC a,zq),
   (ax 1,mulC a,nq),(ax 2,mulC a,zq),(oneR a,mulC a,zq)]

def constCells (a b c : ℕ) : Sparse :=
  [(constantR a b c,ax 0,(b,c,0)),(constantR a b c,ax 2,pq),
   (constantR a b c,leftC a,zq)]

def opCells (a b : ℕ) (k : Key) : Sparse :=
  [(pairR a b,ax 2,pq),(pairR a b,leftC a,zq),
   (pairR a b,rightC b,zq),(pairR a b,k,zq)]

def gateCells (g : Gate) : Sparse :=
  let a := g.2.1
  let b := g.2.2.1
  let c := g.2.2.2
  variableCells a ++ variableCells b ++ variableCells c ++
  if g.1 = 0 then constCells a b c
  else if g.1 = 1 then opCells a b (sumC c) else opCells a c (mulC b)

def forward (p : SystemCode) : Sparse := frame ++ p.flatMap gateCells

def basis3 (j : ℕ) : Triple := fun k => if j = k.val then 1 else 0
def FrameOK (u v : Key → Triple) :=
  (∀ i : Fin 3, u (ax i.val) = basis3 i.val) ∧
  (∀ i : Fin 3, v (ax i.val) = basis3 i.val) ∧ v diffC = ![1,-1,0]

def Checks (u v : Key → Triple) (s : Sparse) := ∀ e ∈ s, Fits u v e

theorem checks_append (u v : Key → Triple) (a b : Sparse) :
    Checks u v (a ++ b) ↔ Checks u v a ∧ Checks u v b := by
  simp only [Checks,List.mem_append]
  constructor
  · exact fun h => ⟨fun e he => h e (.inl he),fun e he => h e (.inr he)⟩
  · exact fun h e he => he.elim (h.1 e) (h.2 e)

theorem dot_vec (u v : Triple) : dot u v = u ⬝ᵥ v := by
  simp only [dot,dotProduct,Fin.sum_univ_three]

/-- A single gauge works simultaneously for all entries. -/
theorem normalize {s : Sparse} (h : Factored (frame ++ s)) :
    ∃ u v, FrameOK u v ∧ Checks u v s := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨hfr,hrest⟩ := (checks_append u v frame s).mp h
  simp only [Checks,frame,List.forall_mem_cons,Fits,qval,pq,zq,nq] at hfr
  norm_num at hfr
  let A : Matrix (Fin 3) (Fin 3) ℚ := fun i => u (ax i.val)
  let B : Matrix (Fin 3) (Fin 3) ℚ := fun i j => v (ax j.val) i
  have base (i j : Fin 3) :
      dot (u (ax i.val)) (v (ax j.val)) = basis3 i.val j := by
    fin_cases i <;> fin_cases j <;> simp [basis3] <;> tauto
  have ab : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change u (ax i.val) ⬝ᵥ v (ax j.val) = _
    rw [← dot_vec,base]
    simp [basis3,Matrix.one_apply,Fin.ext_iff]
  let U : Key → Triple := fun k j => dot (u k) (v (ax j.val))
  let V : Key → Triple := fun k i => dot (u (ax i.val)) (v k)
  have rot (r c) : dot (U r) (V c) = dot (u r) (v c) := by
    have eq₁ : U r = u r ᵥ* B := funext (fun _ => dot_vec _ _)
    have eq₂ : V c = A *ᵥ v c := funext (fun _ => dot_vec _ _)
    rw [eq₁,eq₂,dot_vec,← dotProduct_mulVec,mulVec_mulVec,
      Matrix.mul_eq_one_comm.mp ab,one_mulVec,dot_vec]
  refine ⟨U,V,⟨fun i => funext (base i),?_,?_⟩,?_⟩
  · intro i
    funext j
    simp only [V,base,basis3,eq_comm]
  · funext i
    fin_cases i <;> simp [V] <;> tauto
  · intro e he
    unfold Fits
    rw [rot]
    exact hrest _ he

end SSM.Effective
