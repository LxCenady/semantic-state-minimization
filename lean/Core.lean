import Std

namespace FutureObs

variable {X A Y S : Type}

def run (step : X → A → X) (x : X) : List A → X
  | [] => x
  | a :: w => run step (step x a) w

def Same (step : X → A → X) (obs : X → Y) (x y : X) : Prop :=
  ∀ w, obs (run step x w) = obs (run step y w)

theorem residual (step : X → A → X) (obs : X → Y) {x y : X}
    (eq : Same step obs x y) (a : A) :
    Same step obs (step x a) (step y a) :=
  fun w => eq (a :: w)

theorem necessary (step : X → A → X) (obs : X → Y)
    (enc : X → S) (advance : S → A → S) (readout : S → Y)
    (upd : ∀ x a, enc (step x a) = advance (enc x) a)
    (out : ∀ x, obs x = readout (enc x)) {x y : X}
    (h : enc x = enc y) : Same step obs x y := by
  intro w
  induction w generalizing x y with
  | nil => simp only [run, out, h]
  | cons a w ih =>
    simp only [run]
    apply ih
    rw [upd, upd, h]

def behavior (step : X → A → X) (obs : X → Y) (x : X) : List A → Y :=
  fun w => obs (run step x w)

theorem sufficient (step : X → A → X) (obs : X → Y) :
    (∀ x, behavior step obs x [] = obs x) ∧
    (∀ x a, behavior step obs (step x a) = fun w => behavior step obs x (a :: w)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

-- All binary projections determine the entire word, even with repeated letters.
variable {T : Type} [DecidableEq T]
def proj (a b : T) (xs : List T) := xs.filter (fun z => z == a || z == b)

theorem reconstruct (xs ys : List T)
    (h : ∀ a b, proj a b xs = proj a b ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => simpa [proj] using h b b
  | cons a as ih =>
    cases ys with
    | nil => simpa [proj] using h a a
    | cons b bs =>
      have ab : a = b := by
        have t := h a b
        simp [proj] at t
        exact t.1
      subst b
      have tail : as = bs := by
        apply ih
        intro i j
        have t := h i j
        simp only [proj, List.filter_cons] at t
        split at t
        · exact (List.cons.inj t).2
        · exact t
      rw [tail]

theorem observations_iff_pairs (step : X → A → X) (obs : X → List T) (x y : X) :
    Same step obs x y ↔
    ∀ a b, Same step (fun u => proj a b (obs u)) x y := by
  constructor
  · intro h a b w
    exact congrArg (proj a b) (h w)
  · intro h w
    exact reconstruct _ _ (fun a b => h a b w)

-- Same activity and no asynchronous interloper.
variable {W I : Type}
def Sync (L : I → W → Prop) (i j : I) := ∀ w, L i w ↔ L j w

def Safe (L : I → W → Prop) (between : I → Prop) (i j : I) :=
  Sync L i j ∧ ∀ z, between z → (∃ w, L i w ∧ L z w) → Sync L i z

-- A block contains both endpoints, is synchronous, and has no active holes.
def Block (L : I → W → Prop) (between : I → Prop) (i j : I) (B : I → Prop) :=
  B i ∧ B j ∧ (∀ z, B z → Sync L i z) ∧
  (∀ w z, L i w → between z → L z w → B z)

theorem safe_iff_block (L : I → W → Prop) (between : I → Prop) (i j : I) :
    Safe L between i j ↔ ∃ B, Block L between i j B := by
  constructor
  · rintro ⟨eq, mid⟩
    refine ⟨fun z => z = i ∨ z = j ∨ (between z ∧ Sync L i z), Or.inl rfl,
      Or.inr (Or.inl rfl), ?_, ?_⟩
    · rintro z (rfl | rfl | h)
      · exact fun _ => Iff.rfl
      · exact eq
      · exact h.2
    · intro w z hi hb hz
      exact Or.inr (Or.inr ⟨hb, mid z hb ⟨w,hi,hz⟩⟩)
  · rintro ⟨B, _, hj, syn, closed⟩
    refine ⟨syn j hj, ?_⟩
    rintro z hb ⟨w,hi,hz⟩
    exact syn z (closed w z hi hb hz)

theorem survives {W' : Type} (restrict : W' → W)
    {L : I → W → Prop} {between : I → Prop} {i j : I}
    (h : Safe L between i j) :
    Safe (fun z w => L z (restrict w)) between i j := by
  refine ⟨fun w => h.1 (restrict w), ?_⟩
  rintro z hb ⟨w,hi,hz⟩ w'
  exact h.2 z hb ⟨restrict w,hi,hz⟩ (restrict w')

-- A scalar correction works exactly when all centered cost differences vanish.
theorem cost_quotient (cost : X → S → Int) (p₀ : X) (s t : S) :
    (∃ c, ∀ p, cost p s = cost p t + c) ↔
    ∀ p, cost p s - cost p₀ s = cost p t - cost p₀ t := by
  constructor
  · rintro ⟨c,h⟩ p
    rw [h p, h p₀]
    omega
  · intro h
    refine ⟨cost p₀ s - cost p₀ t, ?_⟩
    intro p
    specialize h p
    omega

-- Strictly ordered token positions. Every layout is a relation on positions.
def Mid (i j z : Nat) : Prop := (i < z ∧ z < j) ∨ (j < z ∧ z < i)
def Join (L : Nat → W → Prop) (i j : Nat) := Safe L (Mid i j) i j

def Legal (L : Nat → W → Prop) (R : Nat → Nat → Prop) :=
  Equivalence R ∧ (∀ i j, R i j → Sync L i j) ∧
  (∀ i j z w, R i j → Mid i j z → L i w → L z w → R i z)

theorem join_equiv (L : Nat → W → Prop) : Equivalence (Join L) := by
  constructor
  · intro i
    exact ⟨fun _ => Iff.rfl, fun z hz => by unfold Mid at hz; omega⟩
  · intro i j h
    refine ⟨fun w => (h.1 w).symm, ?_⟩
    rintro z hz ⟨w,hj,he⟩ u
    have e := h.2 z (Or.symm hz) ⟨w,(h.1 w).mpr hj,he⟩
    exact (h.1 u).symm.trans (e u)
  · intro i j k h g
    refine ⟨fun w => (h.1 w).trans (g.1 w), ?_⟩
    rintro z hz ⟨w,hi,he⟩ u
    have cases' : Mid i j z ∨ z = j ∨ Mid j k z := by
      unfold Mid at *
      omega
    rcases cases' with left | rfl | right
    · exact h.2 z left ⟨w,hi,he⟩ u
    · exact h.1 u
    · exact (h.1 u).trans (g.2 z right ⟨w,(h.1 w).mp hi,he⟩ u)

theorem coarsest (L : Nat → W → Prop) :
    Legal L (Join L) ∧ ∀ R, Legal L R → ∀ i j, R i j → Join L i j := by
  constructor
  · refine ⟨join_equiv L, fun _ _ h => h.1, ?_⟩
    intro i j z w h mid hi hz
    refine ⟨h.2 z mid ⟨w,hi,hz⟩, ?_⟩
    intro y hy
    have m : Mid i j y := by
      unfold Mid at mid hy ⊢
      omega
    exact h.2 y m
  · rintro R ⟨_,s,c⟩ i j h
    refine ⟨s i j h, ?_⟩
    rintro z mid ⟨w,hi,hz⟩
    exact s i z (c i j z w h mid hi hz)

theorem no_split {W' : Type} (L : Nat → W → Prop) (f : W' → W)
    {i j : Nat} (h : Join L i j) : Join (fun a b => L a (f b)) i j :=
  survives f h

#print axioms join_equiv
#print axioms coarsest
#print axioms no_split
#print axioms residual
#print axioms necessary
#print axioms sufficient
#print axioms reconstruct
#print axioms observations_iff_pairs
#print axioms safe_iff_block
#print axioms survives
#print axioms cost_quotient
end FutureObs
