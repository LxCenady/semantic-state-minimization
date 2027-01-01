import DirectSum

/-! The independent public probe bits and private letter bits are paired
coordinatewise. Inactive positions use a reversible relabelling of query bits. -/
noncomputable section
open Finset Real
namespace FDBlock.Letter
abbrev Word (b : ℕ) := Fin b → Bool
abbrev Pair (b : ℕ) := Fin b → Bool × Bool
abbrev Joint (b : ℕ) := Word b × Pair b
abbrev Gate (b : ℕ) := Word b → Word b
abbrev Mid (b : ℕ) := Word b × (Fin b → Fin 3)
variable {b : ℕ}
def tri (a : Bool) (x : Bool × Bool) : Fin 3 :=
  (if x.1 then 1 else 0) + (if a && x.2 then 1 else 0)
def flip (a : Bool) (x : Bool × Bool) :=
  if a then (x.2,x.1) else (x.1,x.1 ^^ x.2)
lemma flip_id (a : Bool) (x : Bool × Bool) : flip a (flip a x) = x := by
  revert a x; decide
lemma invariant (a : Bool) (x : Bool × Bool) : tri a (flip a x) = tri a x := by
  revert a x; decide
lemma separate (a : Bool) (x y : Bool × Bool) :
    x.2 = y.2 → (flip a x).2 = (flip a y).2 → x = y := by revert a x y; decide

def pub (x : Joint b) : Word b := fun k => (x.2 k).2
def priv (x : Joint b) : Word b := fun k => (x.2 k).1
def symbol (a : Word b) (p : Pair b) := fun k => tri (a k) (p k)
def value (g : Gate b) (x : Joint b) : Mid b := (x.1, symbol (g x.1) x.2)
def turn (g : Gate b) (x : Joint b) : Joint b := (x.1, fun k => flip (g x.1 k) (x.2 k))
def swap (g : Gate b) : Joint b ≃ Joint b :=
  Function.Involutive.toPerm (turn g) (by intro x; simp [turn,flip_id])
lemma swap_val (g : Gate b) (x : Joint b) : value g (swap g x) = value g x := by
  change value g (turn g x) = _
  exact Prod.ext rfl (funext fun k => invariant _ _)
lemma recover (g : Gate b) (x y : Joint b) (hi : x.1 = y.1) (hp : pub x = pub y)
    (hs : pub (swap g x) = pub (swap g y)) : x = y := by
  apply Prod.ext hi
  funext k
  have h : (flip (g x.1 k) (x.2 k)).2 = (flip (g y.1 k) (y.2 k)).2 := congrFun hs k
  rw [hi] at h
  exact separate _ _ _ (congrFun hp k) h

def active (a : Word b) := univ.filter fun k => a k = true
def gain (g : Gate b) := mean (fun i => ((active (g i)).card : ℝ))
def bitcost (a : Bool) := if a then log 2 / 2 else log 2

lemma bit_mean (a : Bool) : mean (fun x => log (mult (tri a) x)) = bitcost a := by
  have he (c : Bool) (x : Bool × Bool) :
      (cell (tri c) (tri c x)).card = if c && (x.1 == x.2) then 1 else 2 := by
    have ht : cell (tri c) (tri c x) = univ.filter (fun y => tri c y = tri c x) := by
      ext; simp
    rw [ht]
    clear ht
    revert c x
    decide
  unfold mean mult
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool]
  cases a <;> norm_num [bitcost] <;> ring

lemma letter_mult (g : Gate b) (x : Joint b) :
    mult (value g) x = ∏ k, mult (tri (g x.1 k)) (x.2 k) := by
  classical
  let s := Fintype.piFinset fun k => cell (tri (g x.1 k)) (tri (g x.1 k) (x.2 k))
  have he : cell (value g) (value g x) = s.image (Prod.mk x.1) := by
    ext y
    rcases y with ⟨i,p⟩
    simp only [mem_cell,value,Prod.mk.injEq,mem_image]
    by_cases hi : i = x.1
    · subst i
      simp [s,Fintype.mem_piFinset]
      exact funext_iff
    · simp [hi,Ne.symm hi]
  rw [mult,he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp only [s,Fintype.card_piFinset,Nat.cast_prod,mult]

lemma word_mean (a : Word b) :
    mean (fun p : Pair b => log (∏ k, mult (tri (a k)) (p k))) =
      b * log 2 - (active a).card * (log 2 / 2) := by
  simp only [log_prod _ _ (fun _ _ => (mult_pos _ _).ne')]
  rw [mean_sum (fun k (p : Pair b) => log (mult (tri (a k)) (p k)))]
  have h (k : Fin b) : mean (fun p : Pair b => log (mult (tri (a k)) (p k))) =
      log 2 - (if a k = true then (1 : ℝ) else 0) * (log 2 / 2) := by
    rw [mean_coord k (fun x => log (mult (tri (a k)) x)),bit_mean]
    cases a k <;> simp [bitcost]
    ring
  simp only [h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,sum_boole,active]

theorem value_mean (g : Gate b) :
    mean (fun x => log (mult (value g) x)) = b * log 2 - gain g * (log 2 / 2) := by
  rw [mean_prod]
  simp only [letter_mult,word_mean]
  rw [mean_sub,mean_const]
  simp only [gain,mean,← sum_mul]
  ring

#print axioms value_mean
end FDBlock.Letter
