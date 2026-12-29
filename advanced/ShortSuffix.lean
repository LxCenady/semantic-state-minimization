import AdaptiveTransfer

/-! A finite-horizon lower bound under a semilinear description of the
distinguishing triples. The short suffix is derived, not assumed. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical BigOperators
open SSM.Growth

variable {n : ℕ} {Y : Type}

def mass (x : Counts n) := ∑ i, x i

theorem mass_add (x y : Counts n) : mass (x+y) = mass x + mass y := by
  simp [mass,Finset.sum_add_distrib]

theorem mass_smul (c : ℕ) (x : Counts n) : mass (c • x) = c * mass x := by
  simp [mass,Finset.mul_sum]

theorem mass_zero (x : Counts n) : mass x = 0 ↔ x = 0 := by
  simp [mass,Finset.sum_eq_zero_iff_of_nonneg,funext_iff]

theorem mass_hist (w : Word n) : mass (hist w) = w.length := by
  rw [← List.sum_toFinset_count_eq_length w]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h))

theorem realize_length (x : Counts n) : (realize x).length = mass x := by
  rw [← mass_hist,realizes]

abbrev Triple (n : ℕ) := Counts n × Counts n × Counts n
abbrev Piece (n : ℕ) := Triple n × Finset (Triple n)

def firstMass (t : Triple n) := mass t.1 + mass t.2.1
def lastMass (t : Triple n) := mass t.2.2

def combine (b : Triple n) (G : Finset (Triple n)) (c : Triple n → ℕ) :=
  b + ∑ g ∈ G, c g • g

/-- A finite union of translates of finitely generated additive monoids.
The variables of the relation are the two prefixes and one common suffix. -/
def SemilinearTests (f : Counts n → Y) : Prop :=
  ∃ pieces : Finset (Piece n), ∀ x y z, f (x+z) ≠ f (y+z) ↔
    ∃ p ∈ pieces, ∃ c, combine p.1 p.2 c = (x,y,z)

def prune (c : Triple n → ℕ) (g : Triple n) : ℕ :=
  if firstMass g = 0 then 0 else c g

theorem prune_prefixes (G : Finset (Triple n)) (b : Triple n) (c : Triple n → ℕ) :
    (combine b G (prune c)).1 = (combine b G c).1 ∧
    (combine b G (prune c)).2.1 = (combine b G c).2.1 := by
  have h (g : Triple n) : (prune c g) • g.1 = c g • g.1 ∧
      (prune c g) • g.2.1 = c g • g.2.1 := by
    by_cases z : firstMass g = 0
    · have e : g.1 = 0 ∧ g.2.1 = 0 := by
        simpa only [firstMass,Nat.add_eq_zero_iff,mass_zero] using z
      simp [e]
    · simp [prune,z]
  simp only [combine,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,
    Prod.smul_fst,Prod.smul_snd]
  exact ⟨congrArg _ (Finset.sum_congr rfl (fun i _ => (h i).1)),
    congrArg _ (Finset.sum_congr rfl (fun i _ => (h i).2))⟩

theorem prune_bound (G : Finset (Triple n)) (b : Triple n) (c : Triple n → ℕ)
    (K : ℕ) (base : lastMass b ≤ K) (cap : ∀ g ∈ G, lastMass g ≤ K) :
    lastMass (combine b G (prune c)) ≤ K * (1 + firstMass (combine b G c)) := by
  have step (g : Triple n) (hg : g ∈ G) :
      lastMass ((prune c g) • g) ≤ K * firstMass (c g • g) := by
    have hm : firstMass (c g • g) = c g * firstMass g := by
      simp only [firstMass,Prod.smul_fst,Prod.smul_snd,mass_smul,mul_add]
    have ht : lastMass ((prune c g) • g) = prune c g * lastMass g := by
      simp only [lastMass,Prod.smul_snd,mass_smul]
    rw [ht,hm]
    by_cases h : firstMass g = 0
    · simp [prune,h]
    rw [prune,if_neg h]
    calc
      _ ≤ c g * K := Nat.mul_le_mul_left _ (cap g hg)
      _ ≤ _ := by
        rw [mul_comm (c g) K]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))
  have sums (T : Finset (Triple n)) (sub : T ⊆ G) :
      lastMass (∑ g ∈ T, prune c g • g) ≤ K * firstMass (∑ g ∈ T, c g • g) := by
    induction T using Finset.induction_on with
    | empty => simp [lastMass,mass]
    | @insert g T hg ih =>
      rw [Finset.sum_insert hg,Finset.sum_insert hg]
      have a := step g (sub (Finset.mem_insert_self _ _))
      have i := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      simp only [lastMass,firstMass,Prod.snd_add,Prod.fst_add,mass_add,mul_add] at *
      omega
  have h := sums G (fun _ e => e)
  simp only [combine,lastMass,firstMass,Prod.snd_add,Prod.fst_add,mass_add,mul_add,mul_one] at *
  omega

variable (f : Counts n → Y)

/-- Discard periods changing only the suffix. Every remaining period
costs at least one prefix symbol, so the suffix has linear length. -/
theorem short_suffix (sem : SemilinearTests f) :
    ∃ K : ℕ, ∀ x y, ¬ Future f x y →
      ∃ z, f (x+z) ≠ f (y+z) ∧ mass z ≤ K * (1 + (mass x + mass y)) := by
  obtain ⟨pieces,spec⟩ := sem
  let size := fun p : Piece n => max (lastMass p.1) (p.2.sup lastMass)
  let K := pieces.sup size
  refine ⟨K,?_⟩
  intro x y hn
  obtain ⟨z,hz⟩ := not_forall.mp hn
  obtain ⟨p,hp,c,e⟩ := (spec x y z).mp hz
  have le : size p ≤ K := Finset.le_sup hp
  have small := prune_bound p.2 p.1 c K ((le_max_left _ _).trans le)
    (fun g hg => (Finset.le_sup (f:=lastMass) hg).trans ((le_max_right _ _).trans le))
  obtain ⟨a,b⟩ := prune_prefixes p.2 p.1 c
  rw [e] at a b small
  refine ⟨(combine p.1 p.2 (prune c)).2.2,(spec _ _ _).mpr ?_,small⟩
  exact ⟨p,hp,prune c,Prod.ext a (Prod.ext b rfl)⟩

theorem bounded_reflection (K : ℕ)
    (witness : ∀ x y, ¬ Future f x y →
      ∃ z, f (x+z) ≠ f (y+z) ∧ mass z ≤ K * (1 + (mass x + mass y)))
    (H N : ℕ) (budget : (3*K+1)*N ≤ H)
    {C : Type} (init : C) (update : C → Fin n → C) (read : C → Y)
    (ok : Correct f init update read H) : Reflects f (fun w => w.foldl update init) N := by
  intro u v hu hv eq
  change u.foldl update init = v.foldl update init at eq
  by_cases zero : N = 0
  · subst N
    have h : u = [] := List.length_eq_zero_iff.mp (by omega)
    have g : v = [] := List.length_eq_zero_iff.mp (by omega)
    rw [h,g]
    exact fun _ => rfl
  by_contra ne
  obtain ⟨z,bad,small⟩ := witness (hist u) (hist v) ne
  rw [mass_hist,mass_hist] at small
  have len : (realize z).length ≤ K * (3*N) := by
    rw [realize_length]
    exact small.trans (Nat.mul_le_mul_left _ (by omega))
  have le : N + K*(3*N) ≤ H := by
    rw [show N + K*(3*N) = (3*K+1)*N by ring]
    exact budget
  have hx := ok (u++realize z) (by rw [List.length_append]; omega)
  have hy := ok (v++realize z) (by rw [List.length_append]; omega)
  rw [List.foldl_append,eq,hist_append,realizes] at hx
  rw [List.foldl_append,hist_append,realizes] at hy
  exact bad (hx.symm.trans hy)

/-- The constant is chosen before H, the state type and all algorithms.
A different optimal machine at each finite horizon is allowed. -/
theorem finite_horizon_lower (sem : SemilinearTests f) :
    ∃ B : ℕ, ∀ H : ℕ, ∀ (C : Type) [DecidableEq C] (init : C)
      (update : C → Fin n → C) (read : C → Y), Correct f init update read H →
      (H+1)^degree f ≤ B * reached (fun w => w.foldl update init) H := by
  obtain ⟨K,witness⟩ := short_suffix f sem
  let D := 3*K+1
  refine ⟨D^degree f * overhead f,?_⟩
  intro H C _ init update read ok
  let N := H / D
  have dp : 0 < D := Nat.succ_pos _
  have budget : D*N ≤ H := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have up : H+1 ≤ D*(N+1) := by
    rw [mul_comm]
    exact Nat.lt_of_not_ge fun h =>
      Nat.not_succ_le_self N ((Nat.le_div_iff_mul_le dp).mpr h)
  have refle := bounded_reflection f K witness H N budget init update read ok
  let state := fun w : Word n => w.foldl update init
  have sub : words n N ⊆ words n H := by
    intro w hw
    exact (mem_words w H).mpr (((mem_words w N).mp hw).trans (Nat.div_le_self _ _))
  have mono : reached state N ≤ reached state H :=
    Finset.card_le_card (Finset.image_subset_image sub)
  calc
    _ ≤ (D*(N+1))^degree f := Nat.pow_le_pow_left up _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul_left _ ((state_lower f state N refle).trans (Nat.mul_le_mul_left _ mono))

end
end SSM.Semantic
#print axioms SSM.Semantic.short_suffix
#print axioms SSM.Semantic.finite_horizon_lower
