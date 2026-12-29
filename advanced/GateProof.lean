import ArithmeticBlocks

/-! Soundness and completeness of the arithmetic table construction. -/
namespace SSM.Effective

def rowsAt (x : Valuation) (r : Key) : Triple :=
  let a := r.2.1
  let b := r.2.2.1
  let c := r.2.2.2
  match r.1 with
  | 0 => basis3 a
  | 1 => ![x a,x a,1]
  | 2 => ![x a,0,1]
  | 3 => ![1,x a,1]
  | 4 => ![x a,x b,1]
  | _ => ![(b:ℚ) - c,0,1]

def colsAt (x : Valuation) (r : Key) : Triple :=
  let a := r.2.1
  match r.1 with
  | 0 => basis3 a
  | 6 => ![1,-1,0]
  | 7 => ![1,0,-x a]
  | 8 => ![0,1,-x a]
  | 9 => ![1,1,-x a]
  | _ => ![x a,-1,0]

theorem coord2 (a b c : ℚ) : (![a,b,c] : Triple) 2 = c := rfl

theorem framed (x : Valuation) : Checks (rowsAt x) (colsAt x) frame := by
  norm_num [coord2,Checks,frame,Fits,rowsAt,colsAt,dot,ax,diffC,qval,basis3,pq,nq,zq]

theorem placed (x : Valuation) (a : ℕ) :
    Checks (rowsAt x) (colsAt x) (variableCells a) := by
  norm_num [coord2,Checks,variableCells,Fits,rowsAt,colsAt,dot,ax,diffC,leftC,rightC,sumC,mulC,
    diagR,zeroR,oneR,qval,basis3,pq,nq,zq]

theorem place_gate {x : Valuation} {g : Gate} (h : Holds x g) :
    Checks (rowsAt x) (colsAt x) (gateCells g) := by
  simp only [gateCells,checks_append,placed,true_and]
  unfold Holds at h
  split
  · rename_i ht
    rw [if_pos ht] at h
    norm_num [coord2,Checks,constCells,Fits,rowsAt,colsAt,dot,ax,constantR,leftC,qval,basis3,pq,zq,h]
  · rename_i ht
    rw [if_neg ht] at h
    split
    · rename_i ha
      rw [if_pos ha] at h
      norm_num [coord2,Checks,opCells,Fits,rowsAt,colsAt,dot,ax,pairR,leftC,rightC,sumC,
        qval,basis3,pq,zq,h]
    · rename_i ha
      rw [if_neg ha] at h
      norm_num [coord2,Checks,opCells,Fits,rowsAt,colsAt,dot,ax,pairR,leftC,rightC,mulC,
        qval,basis3,pq,zq,h]

variable {u v : Key → Triple}

def Wire (v : Key → Triple) (a : ℕ) (x : ℚ) :=
  v (leftC a) = ![1,0,-x] ∧ v (rightC a) = ![0,1,-x] ∧
  v (sumC a) = ![1,1,-x] ∧ v (mulC a) = ![x,-1,0]

theorem wire (fr : FrameOK u v) {a : ℕ} (h : Checks u v (variableCells a)) :
    Wire v a (u (diagR a) 0) := by
  have r0 : u (ax 0) = ![1,0,0] := by
    refine (fr.1 0).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  have r1 : u (ax 1) = ![0,1,0] := by
    refine (fr.1 1).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  have r2 : u (ax 2) = ![0,0,1] := by
    refine (fr.1 2).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  have c0 : v (ax 0) = ![1,0,0] := by
    refine (fr.2.1 0).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  have c1 : v (ax 1) = ![0,1,0] := by
    refine (fr.2.1 1).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  have c2 : v (ax 2) = ![0,0,1] := by
    refine (fr.2.1 2).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  norm_num [coord2,Checks,variableCells,Fits,dot,r0,r1,r2,c0,c1,c2,fr.2.2,qval,pq,zq,nq] at h
  obtain ⟨a₀,a₁,b₀,b₁,d₂,de,da,db,e₁,e₂,ea,f₀,f₂,fb,s₀,s₁,es,t₁,t₂,ft⟩ := h
  rw [a₀,a₁,d₂] at da
  rw [b₀,b₁,d₂] at db
  rw [a₀,a₁,e₁,e₂] at ea
  rw [b₀,b₁,f₀,f₂] at fb
  rw [s₀,s₁,e₁,e₂] at es
  rw [t₁,t₂,f₀,f₂] at ft
  simp only [mul_zero,mul_one,zero_add,mul_neg,one_mul,add_zero] at da db ea fb es ft de
  unfold Wire
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [coord2] <;> linarith!

theorem extract_gate (fr : FrameOK u v) {g : Gate} (h : Checks u v (gateCells g)) :
    Holds (fun a => u (diagR a) 0) g := by
  have c0 : v (ax 0) = ![1,0,0] := by
    refine (fr.2.1 0).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  have c2 : v (ax 2) = ![0,0,1] := by
    refine (fr.2.1 2).trans ?_
    funext i; fin_cases i <;> norm_num [basis3,coord2]
  simp only [gateCells,checks_append] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hop⟩ := h
  obtain ⟨a,_,_,_⟩ := wire fr ha
  obtain ⟨_,b,_,b'⟩ := wire fr hb
  obtain ⟨_,c,c',_⟩ := wire fr hc
  unfold Holds
  split at hop
  · rename_i z
    rw [if_pos z]
    norm_num [Checks,constCells,Fits,dot,qval,c0,c2,a,coord2,pq,zq] at hop
    obtain ⟨p,q,t⟩ := hop
    rw [p,q] at t
    linarith
  · rename_i z
    rw [if_neg z]
    split at hop
    · rename_i ad
      rw [if_pos ad]
      norm_num [Checks,opCells,Fits,dot,qval,c2,a,b,c',coord2,pq,zq] at hop
      obtain ⟨p,q,r,t⟩ := hop
      rw [p] at q r t
      linarith
    · rename_i ad
      rw [if_neg ad]
      norm_num [Checks,opCells,Fits,dot,qval,c2,a,c,b',coord2,pq,zq] at hop
      obtain ⟨p,q,r,t⟩ := hop
      rw [p] at q r
      have eq : u (pairR g.2.1 g.2.2.2) 0 = u (diagR g.2.1) 0 := by linarith
      rw [eq] at t
      linarith

theorem forward_correct (p : SystemCode) : Soluble p ↔ Three (forward p) := by
  rw [three_iff]
  constructor
  · rintro ⟨x,ok⟩
    refine ⟨rowsAt x,colsAt x,(checks_append _ _ _ _).mpr ⟨framed x,?_⟩⟩
    intro e he
    obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp he
    exact place_gate (ok g hg) e mem
  · intro h
    obtain ⟨u,v,fr,hs⟩ := normalize h
    refine ⟨fun a => u (diagR a) 0,?_⟩
    intro g hg
    exact extract_gate fr (fun e he => hs e (List.mem_flatMap.mpr ⟨g,hg,he⟩))

end SSM.Effective
#print axioms SSM.Effective.forward_correct
