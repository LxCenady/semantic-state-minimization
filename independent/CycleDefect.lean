import Past

/-! Formalizes the cycle-deletion part of Lemma 4, for scalar integer rewards.
No matrix rank, normalization, or asymptotic two-scale result is claimed. -/
namespace SSM.CycleDefect

variable {Q A : Type}
variable (step : Q → A → Q) (weight : Q → A → Int)

def run (p : Q) : List A → Q
  | [] => p
  | a :: as => run (step p a) as

def score (p : Q) : List A → Int
  | [] => 0
  | a :: as => weight p a + score (step p a) as

def states (p : Q) : List A → List Q
  | [] => [p]
  | a :: as => p :: states (step p a) as

theorem run_append (p : Q) (u v : List A) :
    run step p (u ++ v) = run step (run step p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a as ih => exact ih (step p a)

theorem score_append (p : Q) (u v : List A) :
    score step weight p (u ++ v) = score step weight p u + score step weight (run step p u) v := by
  induction u generalizing p with
  | nil => simp [score, run]
  | cons a as ih => simp [score, run, ih, Int.add_assoc]

theorem states_length (p : Q) (w : List A) :
    (states step p w).length = w.length+1 := by
  induction w generalizing p with
  | nil => rfl
  | cons a as ih => simp [states, ih]

theorem states_split (p q : Q) (w : List A) (mem : q ∈ states step p w) :
    ∃ u v, w = u ++ v ∧ run step p u = q := by
  induction w generalizing p with
  | nil =>
    have : q = p := by simpa [states] using mem
    exact ⟨[], [], rfl, this.symm⟩
  | cons a as ih =>
    simp only [states, List.mem_cons] at mem
    rcases mem with eq | tail
    · exact ⟨[], a :: as, rfl, eq.symm⟩
    · obtain ⟨u,v,eq,r⟩ := ih (step p a) tail
      exact ⟨a::u,v,by simp [eq],r⟩

theorem suffix_simple (p : Q) (u v : List A)
    (h : (states step p (u++v)).Pairwise Ne) : (states step (run step p u) v).Pairwise Ne := by
  induction u generalizing p with
  | nil => exact h
  | cons a as ih =>
    exact ih (step p a) (List.pairwise_cons.mp h).2

def AllCyclesZero : Prop := ∀ p w, run step p w = p → score step weight p w = 0

/-- Remove closed subwalks until no vertex repeats, preserving score and final state. -/
theorem remove_cycles (zero : AllCyclesZero step weight) (p : Q) (w : List A) :
    ∃ v, run step p v = run step p w ∧ score step weight p v = score step weight p w ∧
      (states step p v).Pairwise Ne := by
  classical
  induction w generalizing p with
  | nil => exact ⟨[],rfl,rfl,by simp [states]⟩
  | cons a as ih =>
    obtain ⟨v, endpoint, val, simple⟩ := ih (step p a)
    by_cases mem : p ∈ states step (step p a) v
    · obtain ⟨u,t,split,close⟩ := states_split step (step p a) p v mem
      have close' : run step p (a::u) = p := close
      have zero' : score step weight p (a::u) = 0 := zero p _ close'
      have start : run step p (a::v) = run step p t := by
        rw [split, ← List.cons_append, run_append, close']
      have reward : score step weight p (a::v) = score step weight p t := by
        rw [split, ← List.cons_append, score_append, close', zero']
        simp
      have tail : (states step p t).Pairwise Ne := by
        rw [split] at simple
        have ss := suffix_simple step (step p a) u t simple
        rwa [close] at ss
      exact ⟨t,start.symm.trans endpoint,reward.symm.trans (by simp [score, val]),tail⟩
    · exact ⟨a::v,endpoint,by simp [score,val],List.pairwise_cons.mpr ⟨fun q h e => mem (e ▸ h),simple⟩⟩

theorem bounded_short (B : Nat) (h : ∀ p a, - (B:Int) ≤ weight p a ∧ weight p a ≤ (B:Int))
    (p : Q) (w : List A) : -(B:Int) * (w.length:Int) ≤ score step weight p w ∧ score step weight p w ≤ (B:Int)*(w.length:Int) := by
  induction w generalizing p with
  | nil => simp [score]
  | cons a as ih =>
    have i := ih (step p a)
    have b := h p a
    simp only [score, List.length_cons, Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

/-- Uniform bound for all paths in a finite enumerated state set, no cycle reward. -/
theorem zero_cycles_bounded (all : List Q) (full : ∀ p, p ∈ all) (B : Nat)
    (h : ∀ p a, -(B:Int) ≤ weight p a ∧ weight p a ≤ (B:Int))
    (zero : AllCyclesZero step weight) (p : Q) (w : List A) :
    -(B:Int)*(all.length:Int) ≤ score step weight p w ∧ score step weight p w ≤ (B:Int)*(all.length:Int) := by
  obtain ⟨v,_,val,nd⟩ := remove_cycles step weight zero p w
  have size := Past.length_le (states step p v) all nd (fun q _ => full q)
  rw [states_length] at size
  have ile : (v.length:Int) ≤ (all.length:Int) := by omega
  have b := bounded_short step weight B h p v
  rw [← val]
  constructor
  · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega : -(B:Int) ≤ 0) ile) b.1
  · exact Int.le_trans b.2 (Int.mul_le_mul_of_nonneg_left ile (by omega))

/-- Repeating a nonzero closed walk gives arbitrary integer multiples. -/
def repeatWord (w : List A) : Nat → List A
  | 0 => []
  | n+1 => w ++ repeatWord w n

theorem repeat_score (p : Q) (w : List A) (closed : run step p w = p) (n : Nat) :
    score step weight p (repeatWord w n) = (n:Int) * score step weight p w := by
  induction n with
  | zero => simp [repeatWord,score]
  | succ n ih => simp [repeatWord, score_append, closed, ih, Int.add_mul, Int.add_comm]

/-- Converse: a uniform bound on every path excludes a nonzero closed walk. -/
theorem bounded_zero_cycles (C : Nat)
    (h : ∀ p w, -(C:Int) ≤ score step weight p w ∧ score step weight p w ≤ (C:Int)) : AllCyclesZero step weight := by
  intro p w closed
  have b := h p (repeatWord w (C+1))
  rw [repeat_score step weight p w closed] at b
  simp only [Int.natCast_succ] at b
  by_cases eq : score step weight p w = 0
  · exact eq
  exfalso
  rcases Int.lt_or_gt_of_ne eq with neg|pos
  · have nm : score step weight p w ≤ -1 := by omega
    have mul := Int.mul_le_mul_of_nonneg_left nm (by omega : 0 ≤ ((C+1:Nat):Int))
    simp at mul
    omega
  · have pm : 1 ≤ score step weight p w := by omega
    have mul := Int.mul_le_mul_of_nonneg_left pm (by omega : 0 ≤ ((C+1:Nat):Int))
    simp at mul
    omega


-- Ordered-pair automaton from the manuscript; one scalar (integer) reward.
def pairStep (p : Q × Q) (a : A) : Q × Q := (step p.1 a, step p.2 a)
def pairWeight (p : Q × Q) (a : A) : Int := weight p.1 a - weight p.2 a

theorem pair_score (p : Q × Q) (w : List A) :
    score (pairStep step) (pairWeight weight) p w = score step weight p.1 w - score step weight p.2 w := by
  induction w generalizing p with
  | nil => simp [score]
  | cons a as ih => simp [score,pairWeight,pairStep,ih]; omega

theorem defect_eq (o : Q) (x y : List A) :
    score step weight o (x++y) - score step weight o x - score step weight o y =
      score (pairStep step) (pairWeight weight) (run step o x,o) y := by
  rw [pair_score,score_append]
  simp only [Prod.fst, Prod.snd]
  omega

def DefectBounded (o : Q) : Prop := ∃ C : Nat, ∀ x y,
    -(C:Int) ≤ score step weight o (x++y) - score step weight o x - score step weight o y ∧
      score step weight o (x++y) - score step weight o x - score step weight o y ≤ (C:Int)

/-- Integer-scalar version of the second equivalence in manuscript Lemma 4.
All states accessible from o; the finite list contains all ordered pairs;
B uniformly bounds the scalar pair rewards (automatic for finite alphabets). -/
theorem defect_iff_pair_cycles (o : Q) (all : List (Q × Q)) (full : ∀ p, p ∈ all)
    (B : Nat) (h : ∀ p a, -(B:Int) ≤ pairWeight weight p a ∧ pairWeight weight p a ≤ (B:Int))
    (accessible : ∀ p, ∃ x, run step o x = p) :
    DefectBounded step weight o ↔ AllCyclesZero (pairStep step) (pairWeight weight) := by
  constructor
  · rintro ⟨C, bound⟩
    apply bounded_zero_cycles (pairStep step) (pairWeight weight) (2*C)
    intro p w
    obtain ⟨x, hx⟩ := accessible p.1
    obtain ⟨y, hy⟩ := accessible p.2
    have a := bound x w
    have b := bound y w
    rw [defect_eq, pair_score, hx] at a
    rw [defect_eq, pair_score, hy] at b
    rw [pair_score]
    simp only [Int.natCast_mul, Prod.fst, Prod.snd] at *
    omega
  · intro zero
    refine ⟨B*all.length, ?_⟩
    intro x y
    rw [defect_eq]
    have b := zero_cycles_bounded (pairStep step) (pairWeight weight) all full B h zero (run step o x,o) y
    simpa [Int.natCast_mul, Int.neg_mul] using b

end SSM.CycleDefect
#print axioms SSM.CycleDefect.remove_cycles
#print axioms SSM.CycleDefect.zero_cycles_bounded
#print axioms SSM.CycleDefect.bounded_zero_cycles
#print axioms SSM.CycleDefect.defect_iff_pair_cycles
