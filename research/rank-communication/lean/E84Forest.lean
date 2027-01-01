import E84Plan
open Finset
noncomputable section
namespace E84.Forest
/-! The integer indices are the sorted distinct queried boundaries in one
installed interval. Weight f i counts multiplicity of the request at i. -/

abbrev Fee := ℕ → ℕ → ℕ → ℕ

def charge (mean : Bool) (w : Fee) (f : ℕ → ℕ) (a b t L R : ℕ) :=
  if mean then w a b t * (∑ j ∈ Ioo a b, f j) + L + R
  else w a b t + max L R

variable {mean : Bool} {w : Fee} {f : ℕ → ℕ} {a b t L R : ℕ}

inductive Cost (mean : Bool) (w : Fee) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | leaf (a) : Cost mean w f a (a+1) 0
  | split {a b t L R} (ha : a<t) (hb : t<b) (l : Cost mean w f a t L)
      (r : Cost mean w f t b R) : Cost mean w f a b (charge mean w f a b t L R)

lemma feasible (mean : Bool) (w : Fee) (f : ℕ → ℕ) (h : a<b) :
    ∃ r,Cost mean w f a b r := by
  induction h1 : b-a generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases e : b=a+1
    · subst b; exact ⟨_,.leaf _⟩
    obtain ⟨r,hr⟩ := ih (a:=a+1) (by omega) (by omega)
    exact ⟨_,.split (Nat.lt_succ_self a) (by omega) (.leaf _) hr⟩

def best (mean : Bool) (w : Fee) (f : ℕ → ℕ) (a b : ℕ) : ℕ := by
  classical
  exact if h : a<b then Nat.find (feasible mean w f h) else 0

lemma attainable (mean : Bool) (w : Fee) (f : ℕ → ℕ) (h : a<b) :
    Cost mean w f a b (best mean w f a b) := by
  classical
  rw [best,dif_pos h]
  exact Nat.find_spec (feasible mean w f h)

lemma least {r : ℕ} (h : a<b) (p : Cost mean w f a b r) : best mean w f a b ≤ r := by
  classical
  rw [best,dif_pos h]
  exact Nat.find_min' (feasible mean w f h) p

lemma leaf (mean : Bool) (w : Fee) (f : ℕ → ℕ) (a : ℕ) : best mean w f a (a+1) = 0 :=
  Nat.eq_zero_of_le_zero (least (Nat.lt_succ_self a) (.leaf _))

def atCut (mean : Bool) (w : Fee) (f : ℕ → ℕ) (a b t : ℕ) :=
  charge mean w f a b t (best mean w f a t) (best mean w f t b)

lemma trial (mean : Bool) (w : Fee) (f : ℕ → ℕ) (ha : a<t) (hb : t<b) :
    best mean w f a b ≤ atCut mean w f a b t :=
  least (ha.trans hb) (.split ha hb (attainable _ _ _ ha) (attainable _ _ _ hb))

lemma improvable {r : ℕ} (h : a+1<b) (p : Cost mean w f a b r) :
    ∃ t, a<t ∧ t<b ∧ atCut mean w f a b t ≤ r := by
  cases p with
  | leaf => omega
  | split ha hb l r =>
    have hl := least ha l
    have hr := least hb r
    refine ⟨_,ha,hb,?_⟩
    unfold atCut charge
    cases mean <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

/-- The recurrence is exact for both worst case and unnormalized weighted
total of separate root-to-cut reads. It makes no cache or page assumptions. -/
theorem recurrence (mean : Bool) (w : Fee) (f : ℕ → ℕ) (h : a+1<b) :
    IsLeast {v | ∃ t, a<t ∧ t<b ∧ v=atCut mean w f a b t} (best mean w f a b) := by
  obtain ⟨t,ha,hb,he⟩ := improvable h (attainable mean w f (by omega))
  refine ⟨⟨t,ha,hb,le_antisymm (trial _ _ _ ha hb) he⟩,?_⟩
  rintro _ ⟨i,hi,hj,rfl⟩
  exact trial _ _ _ hi hj
end E84.Forest
