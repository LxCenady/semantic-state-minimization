import OnlineCriterion

/-! Which moduli permit some threshold in the common capped/residue
controller? The answer only uses actual moves and their rational span.
The least such modulus divides every other one. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical
variable {n : ℕ} {Y : Type} (f : Counts n → Y)

/-- For each face, multiplying every integral hidden direction by m
must give the difference of two genuine equivalent histories on it. -/
def Clears (m : ℕ) := ∀ S : Face n, ∀ p ∈ pairs f S,
  (m:ℚ) • (vec p.1 - vec p.2) ∈ moves f S

theorem hidden_on {S : Face n} {v : Space n} (h : v ∈ hidden f S) : On S v := by
  intro i hi
  induction h using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨x,y,hx,hy,_,rfl⟩ := hd
    simp [vec,hx i hi,hy i hi]
  | zero => rfl
  | add _ _ _ _ a b => simp [a,b]
  | smul _ _ _ h => simp [h]

theorem must_clear (p : Policy) (sound : SoundPolicy f p) : Clears f p.modulus := by
  intro S t ht
  change vec t.1 - vec t.2 ∈ hidden f S at ht
  let lift (x : Counts n) : Counts n := fun i =>
    if i ∈ S then p.bound + p.modulus * x i else 0
  have onS (x) : On S (lift x) := by intro i hi; simp [lift,hi]
  have incl : S ⊆ large p (lift t.1) := by
    intro i hi
    simp [large_iff,lift,hi]
  have lab : label p (lift t.1) = label p (lift t.2) := by
    funext i
    by_cases hi : i ∈ S
    · simp [label,lift,hi,Nat.add_mul_mod_self_left]
    · simp [label,lift,hi]
  have delta : (p.modulus:ℚ) • (vec t.1 - vec t.2) =
      vec (lift t.1) - vec (lift t.2) := by
    funext i
    by_cases hi : i ∈ S
    · simp [vec,lift,hi,mul_sub]
    · simp only [Pi.smul_apply,hidden_on f ht i hi,smul_zero]
      simp [vec,lift,hi]
  refine ⟨_,_,onS t.1,onS t.2,sound _ _ lab ?_,delta⟩
  rw [← delta]
  exact Submodule.smul_mem _ _ (hidden_mono f incl ht)

/-- The finite basis in Stability can be used at a prescribed modulus.
Take one maximum of finitely many buffer sizes. -/
theorem policy_at {M : ℕ} (pos : 0 < M) (h : Clears f M) :
    ∃ B, SoundPolicy f ⟨B,M,pos⟩ := by
  have face (S : Face n) : ∃ B, ∀ p ∈ pairs f S, stable f S p B M := by
    obtain ⟨U,mem,lift⟩ := finite_tests f S
    choose b hb using fun i : U => buffered f S i.val (h S _ (mem _ i.property))
    refine ⟨Finset.univ.sup b,lift _ _ ?_⟩
    intro p hp
    let i : U := ⟨p,hp⟩
    exact stable_mono f S p (b i) M _ M
      (Finset.le_sup (f:=b) (Finset.mem_univ i)) (dvd_refl _) (hb i)
  choose b hb using face
  refine ⟨Finset.univ.sup b,policy_of_stable f _ _ pos ?_⟩
  intro S p hp
  exact stable_mono f S p (b S) M _ M
    (Finset.le_sup (f:=b) (Finset.mem_univ S)) (dvd_refl _) (hb S p hp)

theorem policy_iff {M : ℕ} (pos : 0 < M) :
    (∃ B, SoundPolicy f ⟨B,M,pos⟩) ↔ Clears f M := by
  constructor
  · rintro ⟨B,ok⟩
    exact must_clear f ⟨B,M,pos⟩ ok
  · exact policy_at f pos

theorem clear_dvd {m k : ℕ} (h : Clears f m) (dvd : m ∣ k) : Clears f k := by
  obtain ⟨t,rfl⟩ := dvd
  intro S p hp
  have a := times_move f (h S p hp) t
  rwa [mul_comm m t,Nat.cast_mul,mul_smul]

theorem clear_sub {a b : ℕ} (x : Clears f a) (y : Clears f b) (le : b ≤ a) :
    Clears f (a-b) := by
  intro S p hp
  obtain ⟨u,v,hu,hv,rel,eq⟩ := y S p hp
  have neg : -((b:ℚ) • (vec p.1 - vec p.2)) ∈ moves f S :=
    ⟨v,u,hv,hu,fun z => (rel z).symm,by rw [eq,neg_sub]⟩
  rw [Nat.cast_sub le,sub_smul,sub_eq_add_neg]
  exact add_moves f (x S p hp) neg

/-- Feasibility of the *sound policy* at some threshold is exactly
divisibility by one positive integer. Thresholds may vary with the modulus. -/
theorem modulus_spectrum :
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∀ h : 0 < M,
      (∃ B, SoundPolicy f ⟨B,M,h⟩) ↔ d ∣ M := by
  obtain ⟨p,hp⟩ := policy_exists f
  have ex : ∃ d, 0 < d ∧ Clears f d := ⟨_,p.pos,must_clear f p hp⟩
  let d := Nat.find ex
  obtain ⟨pos,good⟩ : 0 < d ∧ Clears f d := Nat.find_spec ex
  refine ⟨d,pos,?_⟩
  intro M h
  rw [policy_iff f h]
  refine ⟨fun ok => Nat.dvd_of_mod_eq_zero ?_,clear_dvd f good⟩
  by_contra ne
  have rem := clear_sub f ok (clear_dvd f good (dvd_mul_right d (M/d))) (Nat.mul_div_le M d)
  rw [← Nat.mod_eq_sub_mul_div] at rem
  exact (Nat.not_le_of_lt (Nat.mod_lt M pos)) (Nat.find_min' ex ⟨Nat.pos_of_ne_zero ne,rem⟩)

end
end SSM.Semantic
#print axioms SSM.Semantic.policy_iff
#print axioms SSM.Semantic.modulus_spectrum
