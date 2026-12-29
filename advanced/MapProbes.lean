import MapFamilies
import MapAvoid
import ShortSuffix

/-! Two fixed suffixes certify membership in the translated face kernel.
They are computed from the target and the face, independently of the
opponent and the family of subspaces. The parity tag is used only when
comparing different supports. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

def unitFace (S : Face n) : Counts n := fun i => if i ∈ S then 1 else 0

def level (x : Counts n) := Nat.log 2 (mass x) + 1

def suffix (x : Counts n) (S : Face n) (t : ℕ) : Counts n :=
  (2^t : ℕ) • unitFace S - x

def target (S : Face n) := vec (unitFace S)

def Hit (H : Family n) (S : Face n) (w : Space n) :=
  ∃ t : ℕ, w - (2:ℚ)^t • target S ∈ H S

def dye (S : Face n) (p : Prop) := decide ((S.card % 2 = 0) ↔ p)

def bit (H : Family n) (x : Counts n) := dye (supp x) (Hit H (supp x) (vec x))

theorem dye_same {S : Face n} {a b : Prop} : dye S a = dye S b ↔ (a ↔ b) := by
  simp only [dye,decide_eq_decide]
  tauto

theorem dye_flip {S T : Face n} (c : S.card+1 = T.card) {a b : Prop} (eq : a ↔ b) :
    dye S a ≠ dye T b := by
  simp only [dye,ne_eq,decide_eq_decide,← c,eq]
  by_cases h : b <;> simp [h] <;> omega

theorem coordinate_le (x : Counts n) (i : Fin n) : x i ≤ mass x :=
  Finset.single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem level_bounds (x : Counts n) :
    mass x < 2^level x ∧ 2^level x ≤ 2*(1+mass x) := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  by_cases h : mass x = 0
  · simp [level,h]
  · rw [level,pow_succ]
    have le := Nat.pow_log_le_self 2 h
    omega

theorem suffix_budget (x : Counts n) (S : Face n) (t : ℕ) (et : t ≤ level x + 1) :
    mass (suffix x S t) ≤ (4*n)*(1+mass x) := by
  have b : 2^t ≤ 4*(1+mass x) := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) et
    rw [pow_succ] at h
    have := (level_bounds x).2
    omega
  calc
    _ ≤ ∑ _ : Fin n, (4*(1+mass x)) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ b
      simp only [suffix,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unitFace]
      split <;> simp
    _ = _ := by simp; ring

variable {x y : Counts n} {S : Face n} {t : ℕ}

theorem pad_eq (hx : On S x) (ht : level x ≤ t) :
    x + suffix x S t = (2^t : ℕ) • unitFace S := by
  funext i
  rw [suffix,Pi.add_apply,Pi.sub_apply]
  apply Nat.add_sub_of_le
  by_cases hi : i ∈ S
  · simp only [Pi.smul_apply,smul_eq_mul,unitFace,if_pos hi,mul_one]
    exact (coordinate_le x i).trans ((level_bounds x).1.le.trans
      (Nat.pow_le_pow_right (by decide) ht))
  · rw [hx i hi]
    exact Nat.zero_le _

theorem suffix_support (x : Counts n) (hy : On S y) (ht : level x ≤ t) :
    supp (y + suffix x S t) = S := by
  have b := ((level_bounds x).1).trans_le (Nat.pow_le_pow_right (by decide) ht)
  ext i
  have c := coordinate_le x i
  by_cases hi : i ∈ S
  · simp only [supp,Finset.mem_filter,Finset.mem_univ,Pi.add_apply,suffix,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,unitFace,if_pos hi,mul_one,hi,true_and,iff_true,↓reduceIte]
    omega
  · simp [supp,suffix,unitFace,hi,hy i hi]

theorem pad_vec (hx : On S x) (ht : level x ≤ t) :
    vec (x + suffix x S t) = (2:ℚ)^t • target S := by
  rw [pad_eq hx ht,vec_scale,target]
  push_cast
  rfl

variable (H : Family n)

theorem aligned_hit (hx : On S x) (ht : level x ≤ t) :
    Hit H S (vec (x + suffix x S t)) :=
  ⟨t,by rw [pad_vec hx ht,sub_self]; exact zero_mem _⟩

theorem test_difference (hx : On S x) (hy : On S y) (ht : level x ≤ t)
    (eq : bit H (x + suffix x S t) = bit H (y + suffix x S t)) :
    ∃ j : ℕ, vec y - vec x + ((2:ℚ)^t - 2^j) • target S ∈ H S := by
  rw [bit,bit,suffix_support _ hx ht,suffix_support _ hy ht,dye_same] at eq
  obtain ⟨j,hj⟩ := eq.mp (aligned_hit H hx ht)
  refine ⟨j,?_⟩
  rw [sub_smul,← pad_vec hx ht,vec_add]
  rw [vec_add] at hj
  convert hj using 1
  abel

theorem hit_translate {S : Face n} {u v : Space n} (h : v-u ∈ H S) :
    Hit H S u ↔ Hit H S v := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,by simpa only [sub_add_sub_cancel] using (H S).add_mem h hj⟩
  · rintro ⟨j,hj⟩
    have e : u-v ∈ H S := by simpa only [neg_sub] using (H S).neg_mem h
    exact ⟨j,by simpa only [sub_add_sub_cancel] using (H S).add_mem e hj⟩

theorem two_probes (hx : On S x) (hy : On S y) :
    (∀ t ∈ ({level x,level x+1} : Finset ℕ),
        bit H (x+suffix x S t) = bit H (y+suffix x S t)) ↔
    vec y - vec x ∈ H S := by
  constructor
  · intro eq
    obtain ⟨i,a⟩ := test_difference H hx hy (le_refl _) (eq (level x) (by simp))
    obtain ⟨j,b⟩ := test_difference H hx hy (Nat.le_succ _) (eq (level x+1) (by simp))
    have c := (H S).sub_mem a b
    rw [add_sub_add_left_eq_sub,← sub_smul,pow_succ] at c
    by_cases zero : ((2:ℚ)^level x - 2^i) - (2^level x * 2 - 2^j) = 0
    · have e := dyadic_eq (i:=level x) (j:=i) (k:=j) (by linarith)
      rwa [e,sub_self,zero_smul,add_zero] at a
    · have h := ((H S).smul_mem_iff zero).mp c
      exact (Submodule.add_mem_iff_left _ ((H S).smul_mem _ h)).mp a
  · intro hv t ht
    have h : level x ≤ t := by simp at ht; omega
    rw [bit,bit,suffix_support _ hx h,suffix_support _ hy h,dye_same]
    apply hit_translate
    rwa [vec_add,vec_add,add_sub_add_right_eq_sub]

theorem probe_positive (hx : On S x) (ht : level x ≤ t) :
    bit H (x + suffix x S t) = decide (S.card % 2 = 0) := by
  rw [bit,suffix_support _ hx ht]
  simp [dye,aligned_hit H hx ht]

end
end SSM.MapCore

#print axioms SSM.MapCore.two_probes
#print axioms SSM.MapCore.suffix_budget
