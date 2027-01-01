import Rate
import Transcript
noncomputable section
open Real Filter Topology FDRelation
namespace FDBlock
variable {X A Y S : Type} {f : X → A → X} {o : X → Y} {ρ : S → Y} {q r : ℕ}

def historyRates (f : X → A → X) (o : X → Y) (q : ℕ) : Set ℝ :=
  {a | ∃ (m : ℕ) (_ : 0 < m) (S : Type) (s : Fintype S)
    (C : S → (Fin m → X) → Prop) (ρ : S → (Fin m → Y)),
    Covered (batch f) (read o) ρ (q^m) C ∧ a = log (@Fintype.card S s) / m}

def hRate (f : X → A → X) (o : X → Y) (q : ℕ) := sInf (historyRates f o q)
def gap (f : X → A → X) (o : X → Y) (q : ℕ) := rate f o q - hRate f o q

lemma h_nonneg {a : ℝ} (h : a ∈ historyRates f o q) : 0 ≤ a := by
  obtain ⟨m,_,T,_,_,_,_,rfl⟩ := h
  by_cases ht : Fintype.card T = 0
  · simp [ht]
  exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht)) (by positivity)

lemma fixed_nonempty [Fintype X] (f : X → A → X) (o : X → Y) (hq : 0 < q) :
    (fixedRates f o q).Nonempty := by
  have h : Canon (batch (m := 1) f) (read o) (q^1) id (read o) := by
    refine ⟨fun _ => ⟨_,rfl⟩,?_,?_⟩
    · rintro _ _ rfl; rfl
    · intro s a
      refine ⟨fun _ => batch f s a,?_⟩
      rintro _ rfl
      exact ⟨⟨0,by simpa using hq⟩,rfl⟩
  exact ⟨_,1,by decide,_,inferInstance,_,_,h,rfl⟩

lemma h_le [Fintype S] {C : S → X → Prop} (H : Covered f o ρ q C) :
    hRate f o q ≤ log (Fintype.card S) := by
  let C' (s : S) (x : Fin 1 → X) := C s (x 0)
  let ρ' (s : S) (_ : Fin 1) := ρ s
  have h : Covered (batch f) (read o) ρ' (q^1) C' := by
    rw [pow_one]
    refine ⟨fun x => H.1 (x 0),?_,fun s a => H.2.2 s (a 0) |>.imp fun row hr x hx => hr (x 0) hx⟩
    intro s x hx
    funext k
    fin_cases k
    exact H.2.1 s _ hx
  exact csInf_le ⟨0,fun _ ha => h_nonneg ha⟩ ⟨1,by decide,S,inferInstance,C',ρ',h,by simp⟩

theorem basic [Fintype X] (f : X → A → X) (o : X → Y) (hq : 0 < q) :
    0 ≤ gap f o q ∧ gap f o q ≤ rate f o q := by
  have sub : fixedRates f o q ⊆ historyRates f o q := by
    rintro _ ⟨m,hm,T,ht,z,p,h,rfl⟩
    exact ⟨m,hm,T,ht,fun s x => z x = s,p,h,rfl⟩
  have hn := fixed_nonempty f o hq
  have hn' := hn.mono sub
  exact ⟨sub_nonneg.mpr (le_csInf hn fun _ hx =>
    csInf_le ⟨0,fun _ ha => h_nonneg ha⟩ (sub hx)),sub_le_self _ (le_csInf hn' fun _ ha => h_nonneg ha)⟩

/-- n and u are the world count and the unnormalised gap in nats.
A and Y are fixed along a family. Every output is realised. -/
def Profile (A Y : Type) [Fintype Y] (q r n : ℕ) (u : ℝ) : Prop :=
  ∃ (X : Type) (_ : Nonempty X) (fx : Fintype X)
    (f : X → A → X) (o : X → Y) (S : Type) (fs : Fintype S) (ρ : S → Y) (C : S → X → Prop),
    Function.Surjective o ∧ Covered f o ρ q C ∧
    @Fintype.card S fs ≤ Fintype.card Y + r ∧ @Fintype.card X fx = n ∧ gap f o q = u

/-- The realised alphabet B may vary, and embeds in the family's fixed
ambient alphabet Y. Only |B| counts towards the free readout states. -/
def Sample (A Y : Type) [Fintype Y] (q r n : ℕ) (u : ℝ) : Prop :=
  ∃ (B : Type) (t : Fintype B), @Fintype.card B t ≤ Fintype.card Y ∧ @Profile A B t q r n u

def values (q r : ℕ) : Set ℝ :=
  {a | ∃ (A Y : Type) (_ : Fintype A) (fy : Fintype Y) (n : ℕ → ℕ) (u : ℕ → ℝ),
    Tendsto n atTop atTop ∧ (∀ i, @Sample A Y fy q r (n i) (u i)) ∧
    a = limsup (fun i => u i / log (n i)) atTop}

def Gamma (b r : ℕ) := sSup (values (2^b) r)
def fraction (q r : ℕ) := log q / log ((q : ℝ) + r/2)

lemma profile_upper [Fintype A] [Fintype Y] {n : ℕ} {u : ℝ} (hq : 1 < q)
    (p : Sample A Y q r n u) :
    0 ≤ u ∧ u ≤ fraction q r * log (Fintype.card Y + (r : ℝ)) +
      (1 - fraction q r) * log n := by
  obtain ⟨B,_,hB,p⟩ := p
  obtain ⟨X,_,_,f,o,T,_,s,C,ho,H,h,rfl,rfl⟩ := p
  obtain ⟨hn,hc⟩ := basic f o (by omega : 0 < q)
  refine ⟨hn,hc.trans ((upper_rate ho H h hq).trans ?_)⟩
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hl : (1 : ℝ) < (q : ℝ) + r/2 := by linarith [(Nat.cast_nonneg (α := ℝ) r)]
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t,_⟩ := H.1 x
  letI : Nonempty T := ⟨t⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by exact_mod_cast h.trans (Nat.add_le_add_right hB r))) (div_nonneg (log_pos hq').le (log_pos hl).le)) le_rfl

theorem value_upper (hq : 1 < q) {a : ℝ} (hx : a ∈ values q r) : a ≤ 1 - fraction q r := by
  obtain ⟨A,Y,_,_,n,u,hn,h,rfl⟩ := hx
  have hl := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  have hl' : Tendsto (fun i => log (n i)) atTop atTop := hl
  let c := fraction q r * log (Fintype.card Y + (r : ℝ))
  have ht : Tendsto (fun i => c / log (n i) + (1 - fraction q r)) atTop (𝓝 (1 - fraction q r)) := by
    simpa using (show Tendsto (fun i => c / log (n i)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop hl').add_const (1 - fraction q r)
  have hz : IsBoundedUnder (· ≥ ·) atTop (fun i => u i / log (n i)) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [hl'.eventually (eventually_gt_atTop 0)] with i hi
    exact div_nonneg (profile_upper hq (h i)).1 hi.le
  apply le_trans _ ht.limsup_eq.le
  apply limsup_le_limsup _ hz.isCoboundedUnder_le ht.isBoundedUnder_le
  filter_upwards [hl'.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_le_iff₀ hi,add_mul,div_mul_cancel₀ _ hi.ne']
  exact (profile_upper hq (h i)).2

#print axioms value_upper
end FDBlock
