import Letter

/-! Joint query lower bound allowing completely arbitrary stored codes
and arbitrary coding of the block replies. -/
noncomputable section
open Finset Real
namespace FDBlock.Letter
variable {b m : ℕ}
abbrev Many (m b : ℕ) := Fin m → Joint b
def groups (x : Many m b) := fun i => (x i).1
def publicBits (x : Many m b) := fun i => pub (x i)
def mids (g : Gate b) (x : Many m b) := fun i => value g (x i)
def exchange (g : Gate b) : Many m b ≃ Many m b := Equiv.piCongrRight fun _ => swap g

variable {S K D : Type} [Fintype S] [Fintype D] [Nonempty D] [Fintype K] [DecidableEq K]
abbrev Msg (m b : ℕ) := Fin ((2^b)^m)

theorem probes (g : Gate b) (z : Many m b → S)
    (d : (K → Many m b) → D) (e : (K → Many m b) → K → Msg m b)
    (r : Many m b → Msg m b)
    (fixed : ∀ x y, mids g x = mids g y → z x = z y)
    (obs : ∀ x y, z x = z y → groups x = groups y)
    (reveal : ∀ x y, z x = z y → r x = r y → mids g x = mids g y)
    (upd : ∀ x y, d x = d y → ∀ k, publicBits (x k) = publicBits (y k) →
        e x k = e y k → z (x k) = z (y k)) :
    Fintype.card K * (m : ℝ) * gain g * log 2 / 4 ≤ log (Fintype.card D) := by
  letI : NeZero ((2^b)^m) := ⟨by positivity⟩
  have hz (x : Many m b) : z (exchange g x) = z x :=
    fixed _ _ (funext fun i => swap_val g (x i))
  have hsep (x y : Many m b) (h : z x = z y) (hj : publicBits x = publicBits y)
      (he : publicBits (exchange g x) = publicBits (exchange g y)) : x = y := by
    exact funext fun k => recover g _ _ (congrFun (obs x y h) k) (congrFun hj k) (congrFun he k)
  have a := local_bound z publicBits (exchange g) (mids g) r hz hsep reveal
  have c := direct_sum z publicBits d e upd
  have hi : log (Fintype.card (Msg m b)) = m * (b * log 2) := by
    simp only [Msg,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have hu : log (Fintype.card (Many m b)) = m * (b * log 2 + b * (log 2 + log 2)) := by
    simp only [Many,Joint,Pair,Word,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow]
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_mul (by norm_num) (by norm_num)]
  have hj : log (Fintype.card (Fin m → Word b)) = m * (b * log 2) := by
    simp [Word,Fintype.card_fun,log_pow]
  have hv : mean (fun x : Many m b => log (mult (mids g) x)) =
      (m : ℝ) * (b * log 2 - gain g * (log 2 / 2)) := by
    unfold mids
    rw [mean_product (value g),Fintype.card_fin,value_mean]
  rw [hi,hv] at a
  rw [hu,hj,hi] at c
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (Fintype.card K))]

#print axioms probes
end FDBlock.Letter
