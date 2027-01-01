import Compile

noncomputable section
open Finset Real Filter Topology FDRelation
namespace FDBlock
variable {X S A Y : Type} {f : X → A → X} {o : X → Y} {q m d : ℕ}

def fixedRates (f : X → A → X) (o : X → Y) (q : ℕ) : Set ℝ :=
  {a | ∃ (m : ℕ) (_ : 0 < m) (S : Type) (s : Fintype S)
    (z : (Fin m → X) → S) (ρ : S → (Fin m → Y)),
    Canon (batch f) (read o) (q^m) z ρ ∧ a = log (@Fintype.card S s) / m}
def rate (f : X → A → X) (o : X → Y) (q : ℕ) := sInf (fixedRates f o q)

lemma rate_le [Fintype S] (hm : 0 < m) {z : (Fin m → X) → S} {ρ : S → (Fin m → Y)}
    (h : Canon (batch f) (read o) (q^m) z ρ) : rate f o q ≤ log (Fintype.card S) / m := by
  refine csInf_le ⟨0,?_⟩ ⟨m,hm,S,inferInstance,z,ρ,h,rfl⟩
  rintro _ ⟨k,_,U,s,_,_,_,rfl⟩
  have hu : 0 ≤ log (Fintype.card U) := by
    by_cases hz : Fintype.card U = 0
    · simp [hz]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  exact div_nonneg hu (by positivity)

lemma full [Fintype X] (f : X → A → X) (o : X → Y) (hq : 0 < q) :
    rate f o q ≤ log (Fintype.card X) := by
  have h : Canon (batch (m := 1) f) (read o) (q^1) id (read o) := by
    refine ⟨fun _ => ⟨_,rfl⟩,?_,?_⟩
    · rintro _ _ rfl; rfl
    · intro s a
      refine ⟨fun _ => batch f s a,?_⟩
      rintro _ rfl
      exact ⟨⟨0,by simpa using hq⟩,rfl⟩
  simpa [Fintype.card_fun] using rate_le (by decide) h

/-- The remaining d coordinates use whole worlds and zero messages.
All m+d public operations may be different. -/
theorem pad {z : (Fin m → X) → S} {ρ : S → (Fin m → Y)}
    (h : Canon (batch f) (read o) (q^(m+d)) z ρ) :
    ∃ (z' : (Fin (m+d) → X) → S × (Fin d → X)) (ρ' : S × (Fin d → X) → (Fin (m+d) → Y)),
      Canon (batch f) (read o) (q^(m+d)) z' ρ' := by
  let z' (x : Fin (m+d) → X) := (z (x ∘ Fin.castAdd d), x ∘ Fin.natAdd m)
  let ρ' (s : S × (Fin d → X)) : Fin (m+d) → Y :=
    Fin.addCases (motive := fun _ => Y) (ρ s.1) (read o s.2)
  refine ⟨z',ρ',fun _ => ⟨_,rfl⟩,?_,?_⟩
  · rintro _ x rfl
    funext k
    refine Fin.addCases (motive := fun k => ρ' (z' x) k = read o x k) ?_ ?_ k
    · intro i
      simp only [ρ', z', Fin.addCases_left]
      exact congrFun (h.2.1 _ (x ∘ Fin.castAdd d) rfl) i
    · intro i
      simp [ρ',z',read]
  · intro s a
    obtain ⟨row,hr⟩ := h.2.2 s.1 (a ∘ Fin.castAdd d)
    refine ⟨fun i => (row i, batch f s.2 (a ∘ Fin.natAdd m)),?_⟩
    rintro x rfl
    obtain ⟨i,hi⟩ := hr (x ∘ Fin.castAdd d) rfl
    exact ⟨i,Prod.ext hi rfl⟩

theorem finite_rate [Fintype X] [Fintype S] [Nonempty X] [Nonempty S]
    {z : (Fin m → X) → S} {ρ : S → (Fin m → Y)} (hm : 0 < m)
    (h : Canon (batch f) (read o) (q^(m+d)) z ρ) :
    rate f o q * (m + (d : ℝ)) ≤ log (Fintype.card S) + d * log (Fintype.card X) := by
  obtain ⟨_,_,h'⟩ := pad h
  have hh := rate_le (by omega) h'
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, log_mul (by positivity) (by positivity), log_pow] at hh
  apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) + d)).mp
  exact hh

end FDBlock
