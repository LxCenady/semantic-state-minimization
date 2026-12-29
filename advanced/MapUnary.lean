import Semantic

/-! A single preselected suffix cannot isolate a unary history with a
Boolean output and trivial full hidden space. The suffix may be chosen
anew for every base history, before the competing history is known. -/
namespace SSM.MapCore
open SSM.Semantic
noncomputable section
open scoped Classical
variable {Y : Type}

def unary (t : ℕ) : Counts 1 := fun _ => t

theorem unary_ext {x y : Counts 1} (h : x 0 = y 0) : x = y := by
  funext i
  exact Subsingleton.elim i (0 : Fin 1) ▸ h

theorem unary_lt {x y : Counts 1} (h : x 0 < y 0) : x < y := by
  refine lt_of_le_of_ne (fun i => ?_) (fun e => h.ne (congrFun e 0))
  rw [Subsingleton.elim i 0]
  exact h.le

theorem unary_future_eq (f : Counts 1 → Y) (full : hidden f Finset.univ = ⊥)
    {x y : Counts 1} (h : Future f x y) : x = y := by
  have mem : vec x - vec y ∈ hidden f Finset.univ :=
    Submodule.subset_span ⟨x,y,fun i hi => (hi (Finset.mem_univ i)).elim,fun i hi => (hi (Finset.mem_univ i)).elim,h,rfl⟩
  rw [full,Submodule.mem_bot,sub_eq_zero] at mem
  exact vec_inj mem

/-- All outputs which occur past this point occur arbitrarily far out.
The threshold is independent of both the base history and the suffix. -/
def RepeatsAfter (f : Counts 1 → Y) (T : ℕ) :=
  ∀ x : Counts 1, T ≤ x 0 → ∀ b : ℕ, ∃ m > b, f x = f (unary m)

theorem finite_repeats [Finite Y] (f : Counts 1 → Y) :
    ∃ T, RepeatsAfter f T := by
  have part (v : Y) : ∃ n : ℕ, ∀ x : Counts 1, n ≤ x 0 → v = f x →
      ∀ b : ℕ, ∃ m > b, v = f (unary m) := by
    by_cases h : ∀ b : ℕ, ∃ m > b, v = f (unary m)
    · exact ⟨0,fun _ _ _ => h⟩
    push_neg at h
    obtain ⟨b,hb⟩ := h
    refine ⟨b+1,fun x hx e => ?_⟩
    exact (hb (x 0) hx (e.trans (congrArg f (unary_ext rfl)))).elim
  choose last late using part
  obtain ⟨T,bound⟩ := Finite.exists_le last
  exact ⟨T,fun x hx => late (f x) x ((bound _).trans hx) rfl⟩

theorem bool_repeats (f : Counts 1 → Bool) (full : hidden f Finset.univ = ⊥) :
    RepeatsAfter f 0 := by
  intro x _ b
  by_contra! h
  have avoids (w : Counts 1) (hw : b < w 0) : f x ≠ f w := by
    have e : unary (w 0) = w := unary_ext rfl
    simpa only [e] using h (w 0) hw
  have fut : Future f (unary (b+1)) (unary (b+2)) := by
    intro z
    have lo := avoids (unary (b+1) + z) (by simp [unary]; omega)
    have hi := avoids (unary (b+2) + z) (by simp [unary]; omega)
    have only_other {c u v : Bool} (p : c ≠ u) (q : c ≠ v) : u = v := by
      clear * - p q
      cases c <;> cases u <;> cases v <;> simp_all
    exact only_other lo hi
  have e : b+1 = b+2 := congrFun (unary_future_eq f full fut) 0
  omega

def UnaryCollision (f : Counts 1 → Y) (x z : Counts 1) (gap : ℕ) :=
  ∃ y : Counts 1, x < y ∧ x 0 + gap < y 0 ∧ f (x+z) = f (y+z) ∧
    vec y - vec x ∉ hidden f Finset.univ

theorem collision_of_repeats (f : Counts 1 → Y) (full : hidden f Finset.univ = ⊥)
    {T : ℕ} (rep : RepeatsAfter f T) (x z : Counts 1) (late : T ≤ x 0 + z 0)
    (gap : ℕ) : UnaryCollision f x z gap := by
  obtain ⟨m,hm,e⟩ := rep (x+z) late (x 0 + gap + z 0)
  let y := unary (m - z 0)
  have far : x 0 + gap < y 0 := by unfold y unary; omega
  have lt : x < y := unary_lt (by omega)
  have eq : unary m = y+z := unary_ext (Nat.sub_add_cancel (by omega : z 0 ≤ m)).symm
  refine ⟨y,lt,far,e.trans (congrArg f eq),?_⟩
  rw [full,Submodule.mem_bot,sub_eq_zero]
  exact fun h => lt.ne (vec_inj h).symm

theorem unary_bool (f : Counts 1 → Bool) (full : hidden f Finset.univ = ⊥) :
    ∀ x z gap, UnaryCollision f x z gap :=
  fun x z => collision_of_repeats f full (bool_repeats f full) x z (Nat.zero_le _)

theorem unary_finite [Finite Y] (f : Counts 1 → Y) (full : hidden f Finset.univ = ⊥) :
    ∃ T : ℕ, ∀ x z : Counts 1, T ≤ x 0 + z 0 → ∀ gap, UnaryCollision f x z gap := by
  obtain ⟨T,h⟩ := finite_repeats f
  exact ⟨T,collision_of_repeats f full h⟩

/-- Even choosing the one suffix as a function of x cannot certify
the kernel condition against every rival. -/
theorem unary_no_single (f : Counts 1 → Bool) (full : hidden f Finset.univ = ⊥)
    (x z : Counts 1) :
    ¬ (∀ y, f (x+z) = f (y+z) → vec y - vec x ∈ hidden f Finset.univ) := by
  obtain ⟨y,_,_,eq,bad⟩ := unary_bool f full x z 0
  exact fun h => bad (h y eq)

/-- A concrete query showing that the hypotheses are consistent. -/
def squareFlag (x : Counts 1) : Bool := decide (Nat.sqrt (x 0) * Nat.sqrt (x 0) = x 0)

theorem square_separates {x y : Counts 1} (lt : x 0 < y 0) : ¬Future squareFlag x y := by
  let k := y 0 + 1
  let z := unary (k*k-x 0)
  have b : x 0 ≤ k*k := by unfold k; nlinarith
  have hx : (x+z) 0 = k*k := Nat.add_sub_of_le b
  have lo : k*k < (y+z) 0 := by change k*k < y 0 + (k*k-x 0); omega
  have hi : (y+z) 0 < (k+1)*(k+1) := by
    have l : (y+z) 0 ≤ k*k+k := by
      change y 0 + (k*k-x 0) ≤ k*k+k
      unfold k
      omega
    nlinarith
  have hx' : squareFlag (x+z) = true := by simp [squareFlag,hx,Nat.sqrt_eq]
  intro h
  have hy := (h z).symm.trans hx'
  rw [squareFlag,decide_eq_true_eq] at hy
  let j := Nat.sqrt ((y+z) 0)
  change j*j = _ at hy
  rcases le_or_gt j k with e|e
  · exact not_lt.mpr (hy.symm.trans_le (Nat.mul_le_mul e e)) lo
  · exact not_lt.mpr ((Nat.mul_le_mul e e).trans_eq hy) hi

theorem hidden_of_square (f : Counts 1 → Y)
    (refines : ∀ x y, f x = f y → squareFlag x = squareFlag y) :
    hidden f Finset.univ = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro v ⟨x,y,_,_,hf,rfl⟩
  have h : Future squareFlag x y := fun z => refines _ _ (hf z)
  have e : x = y := by
    rcases lt_trichotomy (x 0) (y 0) with l|eq|l
    · exact (square_separates l h).elim
    · exact unary_ext eq
    · exact (square_separates l (fun z => (h z).symm)).elim
  rw [e,sub_self]
  exact Submodule.zero_mem _

theorem square_hidden : hidden squareFlag Finset.univ = ⊥ :=
  hidden_of_square squareFlag (fun _ _ => id)

/-- A finite output can mark a transient point separately, so one cannot
in general take threshold zero in unary_finite. -/
def markedSquare (x : Counts 1) : Bool × Bool := (decide (x 0 = 0), squareFlag x)

theorem marked_exception : hidden markedSquare Finset.univ = ⊥ ∧
    ¬ UnaryCollision markedSquare 0 0 0 := by
  refine ⟨hidden_of_square _ (fun _ _ e => congrArg Prod.snd e),?_⟩
  rintro ⟨y,_,far,eq,_⟩
  have hy := congrArg Prod.fst eq
  simp [markedSquare] at hy
  simp [hy] at far

end
end SSM.MapCore
#print axioms SSM.MapCore.unary_bool
#print axioms SSM.MapCore.unary_finite
#print axioms SSM.MapCore.unary_no_single
#print axioms SSM.MapCore.square_hidden
#print axioms SSM.MapCore.marked_exception
