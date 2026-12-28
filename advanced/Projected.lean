import Mathlib.Tactic

/-! Exact projected-write memory at the separated scales of Theorem 7.
Lists store newest writes first. Cons is an update and foldr is the online run.
A lower-bound decoder may even use the length and any encoding of the history. -/
namespace SSM.Digits
noncomputable section
open scoped Classical

variable {D J A : Type} {r s ε : ℝ} {L : ℕ}

/-- Scaled projected digits. The spacing may be attained in a different
coordinate for each pair. No restriction on the number of raw symbols. -/
structure Alphabet (D J : Type) (r s : ℝ) where
  pos : 0 < r
  small : r < 1
  spacing : r ≤ s
  inc : D → J → ℝ
  zero : D
  pad : ∀ j, inc zero j = 0
  bounds : ∀ a j, 0 ≤ inc a j ∧ inc a j ≤ 1-r
  apart : ∀ a b, a ≠ b → ∃ j, s ≤ |inc a j - inc b j|

variable (d : Alphabet D J r s)
def value : List D → J → ℝ
  | [], _ => 0
  | a::w, j => d.inc a j + r * value w j

theorem interval (w : List D) (j : J) :
    0 ≤ value d w j ∧ value d w j ≤ 1-r^w.length := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    rw [value,List.length_cons,pow_succ]
    exact ⟨add_nonneg (d.bounds a j).1 (mul_nonneg d.pos.le ih.1),
      by linarith [(d.bounds a j).2,mul_le_mul_of_nonneg_left ih.2 d.pos.le]⟩

theorem append_value (w v : List D) (j : J) :
    value d (w++v) j = value d w j + r^w.length * value d v j := by
  induction w with
  | nil => simp [value]
  | cons a w ih => rw [List.cons_append,value,ih,value,List.length_cons,pow_succ]; ring

theorem block_gap (w v : List D) (len : w.length = v.length) (ne : w ≠ v) :
    ∃ j, s*r^(w.length-1) ≤ |value d w j - value d v j| := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons a w ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.length_cons,Nat.add_sub_cancel]
      by_cases h : a = b
      · subst b
        have neq : w ≠ v := fun e => ne (e ▸ rfl)
        have hn : w.length ≠ 0 := by
          intro h0
          exact neq ((List.length_eq_zero_iff.mp h0).trans
            (List.length_eq_zero_iff.mp (len.symm.trans h0)).symm)
        obtain ⟨j,hj⟩ := ih v len neq
        refine ⟨j,?_⟩
        rw [value,value,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos d.pos]
        have e : r^w.length = r^(w.length-1) * r := by
          rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
        rw [e]
        linarith [mul_le_mul_of_nonneg_left hj d.pos.le]
      · obtain ⟨j,dist⟩ := d.apart a b h
        refine ⟨j,?_⟩
        have x := interval d w j
        have y := interval d v j
        rw [← len] at y
        have e : s*r^w.length ≤ s - r*(1-r^w.length) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr d.spacing)
            (sub_nonneg.mpr (pow_le_one₀ d.pos.le d.small.le (n:=w.length)))]
        have z := abs_sub_le_iff.mpr (show value d w j - value d v j ≤ 1-r^w.length ∧
            value d v j - value d w j ≤ 1-r^w.length from ⟨by linarith,by linarith⟩)
        have ht := abs_sub_le (value d (a::w) j - value d (b::v) j)
          0 (r * (value d w j - value d v j))
        rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos d.pos] at ht
        have eq : value d (a::w) j - value d (b::v) j - r * (value d w j - value d v j) =
            d.inc a j - d.inc b j := by rw [value,value]; ring
        rw [eq] at ht
        linarith [mul_le_mul_of_nonneg_left z d.pos.le]

def copies (w : List D) : ℕ → List D
  | 0 => []
  | t+1 => w ++ copies w t

theorem copies_length (w : List D) (t : ℕ) : (copies w t).length = w.length * t := by
  induction t with
  | zero => simp [copies]
  | succ t ih => rw [copies,List.length_append,ih,Nat.mul_succ,add_comm]

theorem amplify (w : List D) (t : ℕ) (j : J) :
    (1-r^w.length) * value d (copies w t) j =
      (1-(r^w.length)^t) * value d w j := by
  induction t with
  | zero => simp [copies,value]
  | succ t ih =>
    rw [copies,append_value,pow_succ]
    linear_combination r^w.length * ih

/-- A single finite repetition count works simultaneously for all word pairs. -/
theorem packing (hl : 0 < L) (strict : 2*ε < s*r^(L-1)/(1-r^L)) :
    ∃ t : ℕ, ∀ u v : List.Vector D L, u ≠ v →
      ∃ j, 2*ε < |value d (copies u.val t) j - value d (copies v.val t) j| := by
  have lt := pow_lt_one₀ d.pos.le d.small hl.ne'
  have pos := sub_pos.mpr lt
  have h := (lt_div_iff₀ pos).mp strict
  have g : 0 < s*r^(L-1) := mul_pos (d.pos.trans_le d.spacing) (pow_pos d.pos _)
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h) g) lt
  have sep : (1-r^L)*(2*ε) < (1-(r^L)^t)*(s*r^(L-1)) := by
    linarith [(lt_div_iff₀ g).mp ht]
  refine ⟨t, fun u v ne => ?_⟩
  obtain ⟨j,gap⟩ := block_gap d u.val v.val (u.property.trans v.property.symm)
    (fun e => ne (Subtype.ext e))
  rw [u.property] at gap
  have hx := amplify d u.val t j
  have hy := amplify d v.val t j
  rw [u.property] at hx
  rw [v.property] at hy
  have nn := sub_nonneg.mpr (pow_le_one₀ (pow_nonneg d.pos.le L) lt.le (n:=t))
  refine ⟨j,lt_of_mul_lt_mul_left ?_ pos.le⟩
  conv_rhs => rw [← abs_of_pos pos,← abs_mul,mul_sub,hx,hy,← mul_sub,abs_mul,abs_of_nonneg nn]
  exact sep.trans_le (mul_le_mul_of_nonneg_left gap nn)

theorem snapshot_lower [Fintype D] {S : Type} [Fintype S] (project : A → D)
    (onto : Function.Surjective project) (hl : 0 < L) (strict : 2*ε < s*r^(L-1)/(1-r^L))
    (encode : List A → S) (read : S → ℕ → J → ℝ)
    (ok : ∀ w j, |read (encode w) w.length j - value d (w.map project) j| ≤ ε) :
    Fintype.card D ^ L ≤ Fintype.card S := by
  choose f hf using onto
  obtain ⟨t,pack⟩ := packing d hl strict
  let word (u : List.Vector D L) := (copies u.val t).map f
  have len (u) : (word u).length = L*t := by simp [word,copies_length]
  have fit (u) (j) :
      |read (encode (word u)) (L*t) j - value d (copies u.val t) j| ≤ ε := by
    have h := ok (word u) j
    rw [len] at h
    have e : (word u).map project = copies u.val t := by
      simp [word,List.map_map,show project ∘ f = id from funext hf]
    rwa [e] at h
  rw [← card_vector]
  apply Fintype.card_le_of_injective (fun u => encode (word u))
  intro u v e
  by_contra ne
  obtain ⟨j,hj⟩ := pack u v ne
  have a := fit u j
  change encode (word u) = encode (word v) at e
  rw [e] at a
  have b := fit v j
  have h := abs_sub_le (value d (copies u.val t) j) (read (encode (word v)) (L*t) j)
    (value d (copies v.val t) j)
  rw [abs_sub_comm (value d (copies u.val t) j) (read _ _ _)] at h
  linarith

def buffer (L : ℕ) (w : List D) : List.Vector D L :=
  ⟨(w ++ List.replicate L d.zero).take L,by simp⟩

def shift (project : A → D) (a : A) (z : List.Vector D L) : List.Vector D L :=
  ⟨(project a :: z.val).take L,by simp⟩

theorem online_buffer (project : A → D) (w : List A) :
    w.foldr (shift project) (buffer d L []) = buffer d L (w.map project) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldr_cons,ih]
    apply Subtype.ext
    cases L <;> simp [shift,buffer,List.take_take]

theorem buffer_error (tol : r^L ≤ 2*ε) (w : List D) (j : J) :
    |value d (buffer d L w).val j + r^L / 2 - value d w j| ≤ ε := by
  let v := w ++ List.replicate L d.zero
  have pad : ∀ k, value d (List.replicate k d.zero) j = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,value,d.pad,ih]
  have eq : value d v j = value d w j := by simp [v,append_value,pad]
  have h := append_value d (v.take L) (v.drop L) j
  rw [List.take_append_drop,eq,show (v.take L).length = L by simp [v]] at h
  have pos := pow_nonneg d.pos.le L
  obtain ⟨lo,hi⟩ := interval d (v.drop L) j
  have up : value d (v.drop L) j ≤ 1 :=
    hi.trans (sub_le_self _ (pow_nonneg d.pos.le _))
  change |value d (v.take L) j + r^L / 2 - value d w j| ≤ ε
  rw [abs_le]
  constructor <;> linarith [mul_nonneg pos lo,mul_le_mul_of_nonneg_left up pos]

/-- A clockless fold matching the lower bound even for same-length snapshots. -/
theorem optimal [Fintype D] (project : A → D) (onto : Function.Surjective project)
    (hl : 0 < L) (tol : r^L ≤ 2*ε) (strict : 2*ε < s*r^(L-1)/(1-r^L)) :
    (∃ (init : List.Vector D L) (update : A → List.Vector D L → List.Vector D L)
       (read : List.Vector D L → J → ℝ), ∀ (w : List A) j,
       |read (w.foldr update init) j - value d (w.map project) j| ≤ ε) ∧
    Fintype.card (List.Vector D L) = Fintype.card D ^ L ∧
    ∀ (S : Type) [Fintype S] (encode : List A → S) (read : S → ℕ → J → ℝ),
      (∀ w j, |read (encode w) w.length j - value d (w.map project) j| ≤ ε) →
      Fintype.card D ^ L ≤ Fintype.card S := by
  refine ⟨⟨buffer d L [],shift project,fun z j => value d z.val j + r^L/2,?_⟩,
    card_vector L, fun _ _ => snapshot_lower d project onto hl strict⟩
  intro w j
  rw [online_buffer]
  exact buffer_error d tol _ j

/-- The integer grid of the paper gives the stated spacing, including the
endpoint r=1/b. Distinct projected symbols need only differ at one read. -/
def grid {b : ℕ} (hr : 0 < r) (hr1 : r < 1) (scale : s*((b:ℝ)-1) = 1-r)
    (decay : r*b ≤ 1) (g : D → J → Fin b) (inj : Function.Injective g)
    (z : D) (hz : ∀ j, (g z j).val = 0) (hb : 2 ≤ b) : Alphabet D J r s := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have rs : r ≤ s := by
    apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ)-1 by linarith)
    linarith
  have sp := hr.le.trans rs
  refine ⟨hr,hr1,rs,fun a j => s * (g a j).val,z,fun j => by simp [hz],?_,?_⟩
  · intro a j
    have h : ((g a j).val:ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast (g a j).isLt
    refine ⟨mul_nonneg sp (by positivity),?_⟩
    rw [← scale]
    exact mul_le_mul_of_nonneg_left (by linarith) sp
  · intro a c ne
    obtain ⟨j,h⟩ := Function.ne_iff.mp (fun e => ne (inj e))
    refine ⟨j,?_⟩
    have non : (g a j).val ≠ (g c j).val := fun e => h (Fin.ext e)
    have one : 1 ≤ |((g a j).val:ℝ) - (g c j).val| := by
      rcases lt_or_gt_of_ne non with hlt | hlt
      · have h' : ((g a j).val:ℝ) + 1 ≤ (g c j).val := by exact_mod_cast hlt
        linarith [neg_le_abs (((g a j).val:ℝ) - (g c j).val)]
      · have h' : ((g c j).val:ℝ) + 1 ≤ (g a j).val := by exact_mod_cast hlt
        linarith [le_abs_self (((g a j).val:ℝ) - (g c j).val)]
    rw [← mul_sub,abs_mul,abs_of_nonneg sp]
    exact le_mul_of_one_le_right sp one

variable {V : Type} [AddCommGroup V] [Module ℝ V]
def state (r s : ℝ) (write : A → V) : List A → V
  | [] => 0
  | a::w => r • state r s write w + s • write a

theorem projection (write : A → V) (P : V →ₗ[ℝ] (J → ℝ)) (project : A → D)
    (hits : ∀ a j, s * P (write a) j = d.inc (project a) j)
    (w : List A) (j : J) : P (state r s write w) j = value d (w.map project) j := by
  induction w with
  | nil => simp [state,value]
  | cons a w ih => simp [state,value,ih,hits,add_comm]

/-- One symbol for no write, one for each addressed group. -/
def bit {n : ℕ} (a : Option (Fin n)) (j : Fin n) : Fin 2 :=
  if a = some j then 1 else 0

theorem bit_injective (n : ℕ) : Function.Injective (bit (n:=n)) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j => simpa [bit] using congrFun h j
  | some i =>
    by_contra ne
    have e : y ≠ some i := Ne.symm ne
    simpa [bit,e] using congrFun h i

def binary (n : ℕ) : Alphabet (Option (Fin n)) (Fin n) (1/2) (1/2) :=
  grid (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    bit (bit_injective n) none (by simp [bit]) (by decide)

/-- Any surjective grouping of the 64 addresses. In the lower bound labels
may depend on all raw writes, even ones merged by the grouping. -/
theorem grouped64 (n : ℕ) (g : Fin 64 → Fin n) (onto : Function.Surjective g) :
    (∃ (init : List.Vector (Option (Fin n)) 4)
      (update : Option (Fin 64) → List.Vector (Option (Fin n)) 4 → List.Vector (Option (Fin n)) 4)
      (read : List.Vector (Option (Fin n)) 4 → Fin n → ℝ),
      ∀ (w : List (Option (Fin 64))) j,
        |read (w.foldr update init) j - value (binary n) (w.map (Option.map g)) j| ≤ 1/32) ∧
    Fintype.card (List.Vector (Option (Fin n)) 4) = (n+1)^4 ∧
    ∀ (S : Type) [Fintype S] (encode : List (Option (Fin 64)) → S) (read : S → ℕ → Fin n → ℝ),
      (∀ w j, |read (encode w) w.length j - value (binary n) (w.map (Option.map g)) j| ≤ 1/32) →
      (n+1)^4 ≤ Fintype.card S := by
  have h : Function.Surjective (Option.map g) := by
    rintro (_|j)
    · exact ⟨none,rfl⟩
    · obtain ⟨i,rfl⟩ := onto j
      exact ⟨some i,rfl⟩
  simpa only [Fintype.card_option,Fintype.card_fin] using
    optimal (binary n) (Option.map g) h (L:=4) (ε:=1/32) (by decide) (by norm_num) (by norm_num)

def oneHot : Option (Fin 64) → Fin 64 → ℝ
  | none => 0
  | some i => Pi.single i 1

def groupSum {n : ℕ} (g : Fin 64 → Fin n) : (Fin 64 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Fintype.linearCombination ℝ (fun i j => if g i = j then 1 else 0)

theorem actual_cells {n : ℕ} (g : Fin 64 → Fin n) (w : List (Option (Fin 64))) (j : Fin n) :
    groupSum g (state (1/2) (1/2) oneHot w) j =
      value (binary n) (w.map (Option.map g)) j := by
  apply projection
  intro a k
  change 1/2 * groupSum g (oneHot a) k = 1/2 * ((bit (Option.map g a) k).val:ℝ)
  cases a with
  | none => simp [oneHot,bit]
  | some i =>
    have eq : groupSum g (oneHot (some i)) = (fun j => if g i = j then 1 else 0) := by
      rw [oneHot,groupSum,Fintype.linearCombination_apply,Finset.sum_eq_single i]
      · simp
      · intro l _ h
        simp [Pi.single_eq_of_ne h]
      · simp
    rw [eq]
    by_cases h : g i = k <;> simp [bit,h]

theorem bit_counts :
    (1+1:ℕ)^4 = 2^4 ∧ (4+1:ℕ)^4 = 625 ∧ (16+1:ℕ)^4 = 83521 ∧
    (64+1:ℕ)^4 = 17850625 ∧ (2:ℕ)^24 < 17850625 ∧ 17850625 ≤ (2:ℕ)^25 := by
  norm_num

end
end SSM.Digits
#print axioms SSM.Digits.optimal
#print axioms SSM.Digits.projection
#print axioms SSM.Digits.actual_cells
#print axioms SSM.Digits.grouped64
