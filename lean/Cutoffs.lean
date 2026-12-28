import Std

/- Every deterministic total observation of finite words. A supplied order
   numbers words, with shorter words coming first. Finite alphabets admit
   such an order. We compare reachable states in every ball of one machine. -/
namespace Cutoffs
variable {A O S : Type}
abbrev Word (A : Type) := List A

structure Order (A : Type) where
  code : Word A → Nat
  inj : ∀ u v, code u = code v → u = v
  shorter : ∀ u v, code u < code v → u.length ≤ v.length

variable (F : Word A → O) (R : Order A) (H : Nat)

def Covers (u v : Word A) : Prop :=
  u.length ≤ v.length ∧ ∀ z, v.length + z.length ≤ H → F (u ++ z) = F (v ++ z)

def Named (w : Word A) : Prop :=
  w.length ≤ H ∧ ∀ v, R.code v < R.code w → ¬ Covers F H v w

theorem trans {u v w : Word A} (a : Covers F H u v) (b : Covers F H v w) :
    Covers F H u w := by
  refine ⟨Nat.le_trans a.1 b.1, ?_⟩
  intro z hz
  exact (a.2 z (by have := b.1; omega)).trans (b.2 z hz)

theorem child {u v : Word A} (a : Covers F H u v) (c : A) :
    Covers F H (u ++ [c]) (v ++ [c]) := by
  have := a.1
  refine ⟨by simp; omega, ?_⟩
  intro z hz
  simp only [List.append_assoc]
  exact a.2 ([c] ++ z) (by simp at hz ⊢; omega)

theorem exists_cover (w : Word A) (hw : w.length ≤ H) :
    ∃ u, Named F R H u ∧ Covers F H u w := by
  classical
  suffices aux : ∀ k, ∀ x : Word A, R.code x = k → x.length ≤ H →
      ∃ u, Named F R H u ∧ Covers F H u x from aux _ w rfl hw
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x ex hx
    by_cases bad : ∃ y, R.code y < R.code x ∧ Covers F H y x
    · obtain ⟨y,lt,a⟩ := bad
      obtain ⟨u,hu,b⟩ := ih _ (ex ▸ lt) y rfl (Nat.le_trans a.1 hx)
      exact ⟨u,hu,trans F H b a⟩
    · exact ⟨x,⟨hx,fun y lt a => bad ⟨y,lt,a⟩⟩,Nat.le_refl _,fun z _ => rfl⟩

noncomputable def choose (w : Word A) : Word A :=
  if hw : w.length ≤ H then Classical.choose (exists_cover F R H w hw) else []

theorem chosen (w : Word A) (hw : w.length ≤ H) :
    Named F R H (choose F R H w) ∧ Covers F H (choose F R H w) w := by
  rw [choose,dif_pos hw]
  exact Classical.choose_spec (exists_cover F R H w hw)

noncomputable def step (u : Word A) (c : A) := choose F R H (u ++ [c])

theorem simulate (tail u v : Word A) (hu : Named F R H u) (a : Covers F H u v)
    (ok : v.length + tail.length ≤ H) :
    Named F R H (tail.foldl (step F R H) u) ∧
      Covers F H (tail.foldl (step F R H) u) (v ++ tail) := by
  induction tail generalizing u v with
  | nil => simpa using And.intro hu a
  | cons x xs ih =>
    have le := a.1
    simp only [List.length_cons] at ok
    obtain ⟨b,d⟩ := chosen F R H (u ++ [x]) (by simp; omega)
    have e := ih _ (v ++ [x]) b (trans F H d (child F H a x)) (by simp; omega)
    simpa only [step,List.foldl_cons,List.append_assoc,List.singleton_append] using e

noncomputable def run (w : Word A) := w.foldl (step F R H) []

theorem implements (w : Word A) (hw : w.length ≤ H) :
    Named F R H (run F R H w) ∧ Covers F H (run F R H w) w ∧
      F (run F R H w) = F w := by
  have empty : Named F R H [] := by
    refine ⟨Nat.zero_le _,?_⟩
    intro v lt a
    have eq : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a.1)
    rw [eq] at lt
    omega
  have p : Named F R H (run F R H w) ∧ Covers F H (run F R H w) w := by
    simpa only [List.nil_append,run] using simulate F R H w [] [] empty
      ⟨Nat.le_refl _,fun z _ => rfl⟩ (by simpa using hw)
  exact ⟨p.1,p.2,by simpa using p.2.2 [] (by simpa using hw)⟩

theorem rigid {u v : Word A} (hu : Named F R H u) (hv : Named F R H v)
    (a : Covers F H u v) : u = v := by
  rcases Nat.lt_trichotomy (R.code u) (R.code v) with lt|eq|gt
  · exact False.elim (hv.2 u lt a)
  · exact R.inj u v eq
  · have le := R.shorter v u gt
    have rev : Covers F H v u := ⟨le,fun z h =>
      (a.2 z (by omega)).symm⟩
    exact False.elim (hu.2 v gt rev)

-- At every cutoff simultaneously, the set reached by this machine consists
-- exactly of the names whose own words already fit the cutoff.
theorem all_cutoffs (N : Nat) (ok : N ≤ H) (u : Word A) :
    (∃ w : Word A, w.length ≤ N ∧ run F R H w = u) ↔
      Named F R H u ∧ u.length ≤ N := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨p,q,_⟩ := implements F R H w (Nat.le_trans hw ok)
    exact ⟨p,Nat.le_trans q.1 hw⟩
  · rintro ⟨hu,le⟩
    obtain ⟨p,q,_⟩ := implements F R H u hu.1
    exact ⟨u,le,rigid F R H p hu q⟩

-- Lower bound against arbitrary deterministic competitors. Their state
-- after reading a word is a sufficient input to answer every legal suffix.
theorem necessary (state : Word A → S) (answer : S → Word A → O)
    (correct : ∀ w z, w.length + z.length ≤ H → answer (state w) z = F (w ++ z))
    (u v : Word A) (hu : Named F R H u) (hv : Named F R H v)
    (same : state u = state v) : u = v := by
  have suff : ∀ p q : Word A, p.length ≤ q.length → state p = state q →
      Covers F H p q := by
    intro p q le eq
    refine ⟨le,?_⟩
    intro z hz
    rw [← correct q z hz, ← correct p z (by omega),eq]
  rcases Nat.le_total u.length v.length with le|le
  · exact rigid F R H hu hv (suff u v le same)
  · exact (rigid F R H hv hu (suff v u le same.symm)).symm

theorem nested (K : Nat) (le : H ≤ K) {w : Word A} (hw : Named F R H w) :
    Named F R K w := by
  refine ⟨Nat.le_trans hw.1 le, ?_⟩
  intro v lt a
  exact hw.2 v lt ⟨a.1,fun z h => a.2 z (Nat.le_trans h le)⟩

#print axioms exists_cover
#print axioms implements
#print axioms all_cutoffs
#print axioms necessary
#print axioms nested
end Cutoffs
