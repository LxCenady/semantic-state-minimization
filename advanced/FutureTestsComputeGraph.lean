import FutureTestsComputeSelect

/-! A typed finite graph and an executable backward closure. The data
contain rational coefficients, with the constant coordinate first.
The source domains and the proofs of positivity are not algorithm inputs. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}


structure Graph (P d : ℕ) where
  edges : Fin P → Fin P → ℕ
  menus : Fin P → ℕ
  matrix : ∀ p q, Fin (edges p q) → Fin (d+1) → Fin (d+1) → ℚ
  numerator : ∀ p, Fin (menus p) → Fin (d+1) → ℚ
  denominator : ∀ p, Fin (menus p) → Fin (d+1) → ℚ

namespace Graph
variable (G : Graph P d) {p q : Fin P}

inductive Probe : Fin P → Type
  | now (p : Fin P) (j : Fin (G.menus p)) : Probe p
  | pre {p q : Fin P} (a : Fin (G.edges p q)) (t : Probe q) : Probe p

variable {G}

def Probe.len : {p : Fin P} → G.Probe p → ℕ
  | _, .now _ _ => 0
  | _, .pre _ t => t.len + 1

/-- Forget proof indices only for display. Keep the terminal read. -/
def Probe.trace : {p : Fin P} → G.Probe p → List (ℕ × ℕ × ℕ) × ℕ
  | _, .now _ j => ([],j.val)
  | p, @Probe.pre _ _ _ _ q a t =>
    let u := t.trace
    ((p.val,q.val,a.val)::u.1,u.2)

def Probe.row (b : Bool) : {p : Fin P} → G.Probe p → Vector ℚ (d+1)
  | p, .now _ j => Vector.ofFn (if b then G.numerator p j else G.denominator p j)
  | p, @Probe.pre _ _ _ _ q a t =>
    let v := t.row b
    Vector.ofFn fun i => ∑ j, v[j.val] * G.matrix p q a j i

def Probe.key (t : G.Probe p) : Key d :=
  let u := t.row true
  let v := t.row false
  fun ⟨i,j⟩ => u[i.val] * v[j.val]'(by omega) - v[i.val] * u[j.val]'(by omega)

variable (G)
abbrev Stage := List (Σ p, List (G.Probe p))

def record (f : ∀ p, List (G.Probe p)) : G.Stage :=
  (List.finRange P).map fun p => ⟨p,f p⟩

def atPhase (c : G.Stage) (p : Fin P) : List (G.Probe p) :=
  (c.findSome? fun e => if h : e.1 = p then some (h ▸ e.2) else none).getD []

theorem at_record (f : ∀ p, List (G.Probe p)) (p : Fin P) :
    G.atPhase (G.record f) p = f p := by
  unfold atPhase record
  cases h : List.findSome? _ _ with
  | none =>
    have e := List.findSome?_eq_none_iff.mp h ⟨p,f p⟩
      (List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩)
    simp at e
  | some l =>
    obtain ⟨u,⟨q,v⟩,w,eq,hv,_⟩ := List.findSome?_eq_some_iff.mp h
    have mem : (⟨q,v⟩ : Σ p, List (G.Probe p)) ∈
        (List.finRange P).map (fun r => (⟨r,f r⟩ : Σ p, List (G.Probe p))) := by rw [eq]; simp
    obtain ⟨s,_,e⟩ := List.mem_map.mp mem
    cases e
    dsimp only at hv
    split at hv
    · rename_i same
      subst p
      simp_all
    · contradiction

def candidates (c : G.Stage) (p : Fin P) : List (G.Probe p) :=
  (List.finRange (G.menus p)).map (Probe.now p) ++
    ((List.finRange P).flatMap fun q => (List.finRange (G.edges p q)).flatMap fun a =>
      (G.atPhase c q).map (Probe.pre a)) ++ G.atPhase c p

theorem mem_candidates (c : G.Stage) (t : G.Probe p) :
    t ∈ G.candidates c p ↔
      (∃ j, Probe.now p j = t) ∨
      (∃ q a u, u ∈ G.atPhase c q ∧ Probe.pre (p:=p) a u = t) ∨ t ∈ G.atPhase c p := by
  simp only [candidates,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_finRange,
    true_and,or_assoc]

def run : ℕ → G.Stage
  | 0 => []
  | n+1 =>
    let c := run n
    G.record fun p => keep Probe.key (G.candidates c p)

def batch (n : ℕ) (p : Fin P) := G.atPhase (G.run n) p

theorem batch_succ (n : ℕ) (p : Fin P) :
    G.batch (n+1) p = keep Probe.key (G.candidates (G.run n) p) := by
  rw [batch,run,at_record]

theorem short (n : ℕ) (t : G.Probe p) (h : t ∈ G.batch n p) : t.len < n := by
  induction n generalizing p with
  | zero => simp [batch,run,atPhase] at h
  | succ n ih =>
    rw [batch_succ] at h
    have mem := (keep_spec _ _).1 h
    rcases (G.mem_candidates _ _).mp mem with ⟨j,rfl⟩|⟨q,a,u,hu,rfl⟩|ht
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (ih u hu)
    · exact Nat.lt_succ_of_lt (ih t ht)

def limit (P d : ℕ) := P * (d+1).choose 2

def select (p : Fin P) := G.batch (limit P d) p

theorem output_count :
    ∑ p, (G.select p).length ≤ limit P d := by
  have count (p) (n : ℕ) : (G.batch n p).length ≤ (d+1).choose 2 := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [batch_succ]; exact keep_count _ _
  exact (Finset.sum_le_sum (fun i _ => count i (limit P d))).trans_eq (by simp [limit])

end Graph
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.Graph.output_count
#print axioms SSM.FutureTests.Compute.Graph.short
