import Stability

/-! One threshold and one modulus serve every admissible counter map.
The finite information has an explicit update independent of the counters. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical
variable {n : ℕ} {Y : Type}

structure Policy where
  bound : ℕ
  modulus : ℕ
  pos : 0 < modulus

abbrev Label (p : Policy) (n : ℕ) := Fin n → Fin (p.bound + 1) × Fin p.modulus

def label (p : Policy) (x : Counts n) : Label p n :=
  fun i => (⟨min (x i) p.bound, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨x i % p.modulus,Nat.mod_lt _ p.pos⟩)

def advance (p : Policy) (l : Label p n) (z : Counts n) : Label p n :=
  fun i => (⟨min ((l i).1.val + z i) p.bound,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨((l i).2.val + z i) % p.modulus, Nat.mod_lt _ p.pos⟩)

theorem label_update (p : Policy) (x z : Counts n) :
    advance p (label p x) z = label p (x+z) := by
  funext i
  apply Prod.ext
  · apply Fin.ext
    change min (min (x i) p.bound + z i) p.bound = min (x i + z i) p.bound
    omega
  · apply Fin.ext
    exact Nat.mod_add_mod _ _ _

def large (p : Policy) (x : Counts n) : Face n :=
  Finset.univ.filter (fun i => p.bound ≤ x i)

theorem large_iff (p : Policy) (x : Counts n) (i) : i ∈ large p x ↔ p.bound ≤ x i := by
  simp [large]

theorem large_mono (p : Policy) (x z : Counts n) : large p x ⊆ large p (x+z) := by
  intro i hi
  exact (large_iff _ _ _).mpr (((large_iff _ _ _).mp hi).trans (Nat.le_add_right _ _))

theorem caps {p : Policy} {x y : Counts n} (h : label p x = label p y) (i) :
    min (x i) p.bound = min (y i) p.bound :=
  congrArg (fun l : Label p n => (l i).1.val) h

theorem residues {p : Policy} {x y : Counts n} (h : label p x = label p y) (i) :
    x i ≡ y i [MOD p.modulus] :=
  congrArg (fun l : Label p n => (l i).2.val) h

theorem large_eq {p : Policy} {x y : Counts n} (h : label p x = label p y) :
    large p x = large p y := by
  ext i
  rw [large_iff,large_iff]
  have := caps h i
  omega

theorem label_support {p : Policy} {x y : Counts n} (h : label p x = label p y) :
    On (large p x) (vec x - vec y) := by
  intro i hi
  rw [large_iff] at hi
  have := caps h i
  have e : x i = y i := by omega
  simp [vec,e]

/-- Equal labels give a common deep offset and coordinate differences
divisible by the modulus. Even a zero threshold is permitted. -/
theorem peel {p : Policy} {x y : Counts n} (h : label p x = label p y) :
    ∃ w a b : Counts n, deep (large p x) p.bound w ∧
      x = p.modulus • a + w ∧ y = p.modulus • b + w := by
  let w := fun i => min (x i) (y i)
  have split (z : Counts n) (le : ∀ i, w i ≤ z i)
      (mod : ∀ i, w i ≡ z i [MOD p.modulus]) :
      z = p.modulus • (fun i => (z i - w i) / p.modulus) + w := by
    funext i
    have div := (Nat.modEq_iff_dvd' (le i)).mp (mod i)
    change z i = p.modulus * ((z i - w i) / p.modulus) + w i
    rw [mul_comm,Nat.div_mul_cancel div,Nat.sub_add_cancel (le i)]
  have hw (i : Fin n) : w i ≡ x i [MOD p.modulus] := by
    rcases le_total (x i) (y i) with l|l
    · unfold w; rw [min_eq_left l]
    · unfold w; rw [min_eq_right l]; exact (residues h i).symm
  refine ⟨w,_,_,?_,split x (fun _ => min_le_left _ _) hw,
    split y (fun _ => min_le_right _ _) (fun i => (hw i).trans (residues h i))⟩
  intro i hi
  exact le_min ((large_iff _ _ _).mp hi)
    ((large_iff _ _ _).mp (by rw [← large_eq h]; exact hi))

def SoundPolicy (f : Counts n → Y) (p : Policy) : Prop :=
  ∀ x y, label p x = label p y → vec x - vec y ∈ hidden f (large p x) → Future f x y

theorem policy_of_stable (f : Counts n → Y) (B M : ℕ) (pos : 0 < M)
    (h : ∀ S, ∀ q ∈ pairs f S, stable f S q B M) :
    SoundPolicy f ⟨B,M,pos⟩ := by
  let p : Policy := ⟨B,M,pos⟩
  intro x y eq hv
  obtain ⟨w,a,b,hw,ex,ey⟩ := peel eq
  have hp : (a,b) ∈ pairs f (large p x) := by
    change vec a - vec b ∈ hidden f (large p x)
    apply ((hidden f (large p x)).smul_mem_iff
      (by exact_mod_cast pos.ne' : (M:ℚ) ≠ 0)).mp
    have ed : vec x - vec y = (M:ℚ) • (vec a - vec b) := by
      rw [ex,ey,vec_add,vec_add,vec_scale,vec_scale,add_sub_add_right_eq_sub,smul_sub]
    rwa [← ed]
  have out := h _ _ hp w hw M (dvd_refl _)
  rw [ex,ey]
  exact out

theorem policy_exists (f : Counts n → Y) : ∃ p, SoundPolicy f p := by
  obtain ⟨B,M,pos,h⟩ := uniform f
  exact ⟨_,policy_of_stable f B M pos h⟩

end
end SSM.Semantic
#print axioms SSM.Semantic.label_update
#print axioms SSM.Semantic.policy_exists
