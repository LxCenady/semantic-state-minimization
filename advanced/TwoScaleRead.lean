import TwoScaleUpper
import RowsTokens

/-! Remove all public inputs to the upper-bound transition. At readout the
length is redundant for K ≥ 1, including the empty word. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

variable {S J B : Type} {K N : ℕ}

def plain (c : Machine A S) (s : S) (a : A) := c.next s 0 0 a

theorem blind_fold (c : Machine A S) (hb : Blind c) (w : List A) :
    c.state K w = w.foldl (plain c) c.initial := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a ih =>
    rw [Machine.update,ih,List.foldl_append]
    exact hb _ _ _ _ _ _

theorem blind_read [Fintype A] (d' : System Q A J) (pos : 0 < K)
    {c : Machine A S} (hb : Blind c) {legal : (J → ℤ) → B → Prop}
    (works : d'.Solves K N c legal) :
    ∃ read : S → (List A → ℕ) → B, ∀ w : List A, w.length ≤ N →
      legal (d'.total d'.o w) (read (w.foldl (plain c) c.initial) (hist K w)) := by
  obtain ⟨f,hf⟩ := works
  refine ⟨fun s g => f s (SSM.Rows.textLength g) g,?_⟩
  intro w hw
  dsimp only
  rw [SSM.Rows.textLength_hist pos,← blind_fold (K:=K) c hb w]
  exact hf w hw

/-- The comparator uses an ordinary deterministic fold and exact readout.
All private control is included in S. -/
def strictCosts (K N : ℕ) : Set ℕ :=
  {n | ∃ (S : Type) (_ : Fintype S) (s : S) (next : S → A → S)
      (read : S → (List A → ℕ) → Fin d → ℤ), n = Fintype.card S ∧
    ∀ w : List A, w.length ≤ N → read (w.foldl next s) (hist K w) = M.total M.o w}

/-- A more powerful machine sees length and the entire *current* table
before each update and again at readout. -/
def oracleCosts (K N : ℕ) : Set ℕ :=
  {n | ∃ (S : Type) (_ : Fintype S) (c : Machine A S),
    n = Fintype.card S ∧ M.Outputs K N c id}

def strictMin (K N : ℕ) := sInf (strictCosts M K N)
def oracleMin (K N : ℕ) := sInf (oracleCosts M K N)

theorem grant (K N : ℕ) : strictCosts M K N ⊆ oracleCosts M K N := by
  rintro n ⟨S,fs,s,f,read,rfl,ok⟩
  let c : Machine A S := ⟨s,fun t _ _ a => f t a⟩
  have h : Blind c := fun _ _ _ _ _ _ => rfl
  refine ⟨S,fs,c,rfl,fun t _ => read t,?_⟩
  intro w len
  rw [Machine.reply,blind_fold c h]
  exact ok w len

theorem to_strict [Fintype A] (hk : 0 < K) [Fintype S]
    {c : Machine A S} (hb : Blind c) (ok : M.Outputs K N c id) :
    Fintype.card S ∈ strictCosts M K N := by
  obtain ⟨read,hr⟩ := blind_read M hk hb
    (legal:=fun f b => b = f) (N:=N) ok
  exact ⟨S,inferInstance,c.initial,plain c,read,rfl,hr⟩

variable [Fintype Q] [Fintype A]

theorem least (K N : ℕ) (hk : 0 < K) :
    IsLeast (strictCosts M K N) (strictMin M K N) ∧
    IsLeast (oracleCosts M K N) (oracleMin M K N) ∧
    0 < oracleMin M K N ∧ oracleMin M K N ≤ strictMin M K N := by
  obtain ⟨_,h⟩ := upper M 0
  obtain ⟨S,f,c,hb,ok,_⟩ := h K N hk
  have e := to_strict M hk hb ok
  have a : strictMin M K N ∈ strictCosts M K N := Nat.sInf_mem ⟨_,e⟩
  have b : oracleMin M K N ∈ oracleCosts M K N := Nat.sInf_mem ⟨_,grant M _ _ e⟩
  refine ⟨⟨a,fun _ hm => Nat.sInf_le hm⟩,⟨b,fun _ hm => Nat.sInf_le hm⟩,
    ?_,Nat.sInf_le (grant M _ _ a)⟩
  obtain ⟨T,ft,t,eq,_⟩ := b
  have : Nonempty T := ⟨t.initial⟩
  exact eq.symm ▸ (Fintype.card_pos (α:=T))

end
end SSM.TwoScale

#print axioms SSM.TwoScale.blind_read
#print axioms SSM.TwoScale.least
