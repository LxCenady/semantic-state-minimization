import Profile
import Mathlib.Analysis.Subadditive

/-! Fekete's lemma applies to both state counts. The quantifiers allow an
entirely new finite code and arbitrary joint channel in each block. -/
noncomputable section
open Real Filter Topology FDRelation
namespace FDBlock
variable {X A Y : Type} {f : X → A → X} {o : X → Y} {q m n k j : ℕ} {fix : Bool}

def admissible (fix : Bool) (f : X → A → X) (o : X → Y) (q m k : ℕ) :=
  ∃ (S : Type) (t : Fintype S) (C : S → (Fin m → X) → Prop) (ρ : S → Fin m → Y),
    Covered (batch f) (read o) ρ (q^m) C ∧ @Fintype.card S t = k ∧
    (fix = true → ∃ z : (Fin m → X) → S, C = (fun s x => z x = s))

theorem concatenate (h : admissible fix f o q m k) (h' : admissible fix f o q n j) :
    admissible fix f o q (m+n) (k*j) := by
  classical
  obtain ⟨S,_,B,r,h,hk,hb⟩ := h
  obtain ⟨T,_,C,v,h',hj,hc⟩ := h'
  let P (s : S × T) (x : Fin (m+n) → X) :=
    B s.1 (x ∘ Fin.castAdd n) ∧ C s.2 (x ∘ Fin.natAdd m)
  let rd (s : S × T) : Fin (m+n) → Y :=
    Fin.addCases (motive := fun _ => Y) (r s.1) (v s.2)
  refine ⟨S × T,inferInstance,P,rd,⟨?_,?_,?_⟩,by rw [Fintype.card_prod,hk,hj],?_⟩
  · intro x
    obtain ⟨u,hu⟩ := h.1 (x ∘ Fin.castAdd n)
    obtain ⟨w,hw⟩ := h'.1 (x ∘ Fin.natAdd m)
    exact ⟨(u,w),hu,hw⟩
  · intro s x hx
    funext i
    refine Fin.addCases (motive := fun i => rd s i = read o x i) ?_ ?_ i
    · intro a
      simp only [rd,Fin.addCases_left]
      exact congrFun (h.2.1 _ _ hx.1) a
    · intro a
      simp only [rd,Fin.addCases_right]
      exact congrFun (h'.2.1 _ _ hx.2) a
  · intro s a
    obtain ⟨u,hu⟩ := h.2.2 s.1 (a ∘ Fin.castAdd n)
    obtain ⟨w,hw⟩ := h'.2.2 s.2 (a ∘ Fin.natAdd m)
    let e := Fintype.equivFinOfCardEq
      (show Fintype.card (Fin (q^m) × Fin (q^n)) = q^(m+n) by simp [pow_add])
    refine ⟨fun i => (u (e.symm i).1,w (e.symm i).2),fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hu _ hx.1
    obtain ⟨l,hl⟩ := hw _ hx.2
    refine ⟨e (i,l),?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hi,hl⟩
  · intro hf
    obtain ⟨z,hz⟩ := hb hf
    obtain ⟨y,hy⟩ := hc hf
    refine ⟨fun x => (z (x ∘ Fin.castAdd n),y (x ∘ Fin.natAdd m)),?_⟩
    funext s x
    simp [P,hz,hy,Prod.ext_iff]

variable [Fintype X]
lemma available (fix : Bool) (f : X → A → X) (o : X → Y) (hq : 0 < q) (m : ℕ) :
    ∃ k, admissible fix f o q m k := by
  refine ⟨Fintype.card (Fin m → X),(Fin m → X),inferInstance,fun s x => x = s,read o,⟨fun _ => ⟨_,rfl⟩,?_,?_⟩,rfl,
    fun _ => ⟨id,rfl⟩⟩
  · rintro _ _ rfl; rfl
  · intro s a
    refine ⟨fun _ => batch f s a,?_⟩
    rintro _ rfl
    exact ⟨⟨0,by positivity⟩,rfl⟩

open Classical in
def states (fix : Bool) (f : X → A → X) (o : X → Y) (hq : 0 < q) (m : ℕ) :=
  Nat.find (available fix f o hq m)
lemma achieves (fix : Bool) (f : X → A → X) (o : X → Y) (hq : 0 < q) (m : ℕ) :
    admissible fix f o q m (states fix f o hq m) := by
  classical exact Nat.find_spec (available fix f o hq m)

variable [Nonempty X]
lemma states_pos (fix : Bool) (f : X → A → X) (o : X → Y) (hq : 0 < q) (m : ℕ) :
    0 < states fix f o hq m := by
  obtain ⟨S,_,C,ρ,h,he,_⟩ := achieves fix f o hq m
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s,_⟩ := h.1 (fun _ => x)
  rw [← he]
  exact Fintype.card_pos_iff.mpr ⟨s⟩

theorem subadd (fix : Bool) (f : X → A → X) (o : X → Y) (hq : 0 < q) :
    Subadditive (fun m => log (states fix f o hq m)) := by
  classical
  intro u v
  have hh := Nat.find_min' (available fix f o hq (u+v))
    (concatenate (achieves fix f o hq u) (achieves fix f o hq v))
  have hp (m) : (0:ℝ) < states fix f o hq m := by exact_mod_cast states_pos fix f o hq m
  rw [← log_mul (hp u).ne' (hp v).ne']
  apply log_le_log (hp _)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr hh

theorem batch_limit (fix : Bool) (f : X → A → X) (o : X → Y) (hq : 0 < q) :
    Tendsto (fun m : ℕ => log (states fix f o hq m) / m) atTop
      (𝓝 (if fix then rate f o q else hRate f o q)) := by
  classical
  have hnn : BddBelow (Set.range fun m : ℕ => log (states fix f o hq m) / m) := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,rfl⟩
    exact div_nonneg (log_nonneg (by exact_mod_cast states_pos fix f o hq m)) (by positivity)
  let B := if fix then fixedRates f o q else historyRates f o q
  have he (a : ℝ) : a ∈ B ↔ ∃ m k, 0 < m ∧ admissible fix f o q m k ∧ a = log k / m := by
    cases fix
    · simp only [B, Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨m,hm,S,t,C,r,h,rfl⟩
        exact ⟨m,_,hm,⟨S,t,C,r,h,rfl,by simp⟩,rfl⟩
      · rintro ⟨m,_,hm,⟨S,t,C,r,h,rfl,_⟩,rfl⟩
        exact ⟨m,hm,S,t,C,r,h,rfl⟩
    · simp only [B, if_true]
      constructor
      · rintro ⟨m,hm,S,t,z,r,h,rfl⟩
        exact ⟨m,_,hm,⟨S,t,_,r,h,rfl,fun _ => ⟨z,rfl⟩⟩,rfl⟩
      · rintro ⟨m,_,hm,⟨S,t,C,r,h,rfl,hf⟩,rfl⟩
        obtain ⟨z,rfl⟩ := hf rfl
        exact ⟨m,hm,S,t,z,r,h,rfl⟩
  have hm (m) (hp : 0 < m) : log (states fix f o hq m) / m ∈ B :=
    (he _).mpr ⟨m,_,hp,achieves _ _ _ _ _,rfl⟩
  have hn : BddBelow B := by
    refine ⟨0,fun a h => ?_⟩
    obtain ⟨m,k,_,_,rfl⟩ := (he _).mp h
    by_cases hk : k = 0
    · simp [hk]
    exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)) (by positivity)
  have eq : (subadd fix f o hq).lim = sInf B := by
    apply le_antisymm
    · apply le_csInf ⟨_,hm 1 (by decide)⟩
      intro a ha
      obtain ⟨m,k,h,hk,rfl⟩ := (he a).mp ha
      apply le_trans ((subadd fix f o hq).lim_le_div hnn h.ne')
      exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast states_pos fix f o hq m)
        (Nat.cast_le.mpr (Nat.find_min' (available fix f o hq m) hk))) (by positivity)
    · rw [Subadditive.lim]
      refine le_csInf (by simp) ?_
      rintro _ ⟨m,h,rfl⟩
      exact csInf_le hn (hm m h)
  have hh := (subadd fix f o hq).tendsto_lim hnn
  rw [eq] at hh
  cases fix <;> exact hh

#print axioms batch_limit
end FDBlock
