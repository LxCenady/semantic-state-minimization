import RowsBasis

/-! Fixed-width, one-pass profile readout. The free statistic is consumed
only by the decoder. The state includes all finite controls. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
open scoped Classical
variable {A I : Type} {K N L : ℕ}

def rational (f : List A → I → ℤ) (w : List A) (i : I) : ℚ := f w i

theorem coordinate (f : List A → I → ℤ) (xs : Batch A) (i : I) :
    score (rational f) xs i = ((score (fun w => f w i) xs : ℤ) : ℚ) := by
  induction xs with
  | nil => simp [score]
  | cons w xs ih =>
    change (rational f w + score (rational f) xs) i =
      ((f w i + score (fun v => f v i) xs : ℤ) : ℚ)
    rw [Pi.add_apply,ih,Int.cast_add]
    rfl

structure Program (A I : Type) (L : ℕ) where
  Q : I → Type
  finite : ∀ i, Fintype (Q i)
  c : ∀ i, Controller A (Q i)
  f : List A → I → ℤ
  tracks : ∀ i, (c i).Tracks (fun w => f w i)
  defect : ∀ i, Defect (fun w => f w i) L
  bound : ∀ i w, |f w i| ≤ (L:ℤ) * w.length

namespace Program
variable (d : Program A I L)
attribute [instance] Program.finite

def target := rational d.f

theorem zero : d.target [] = 0 := by
  funext i
  simp [target,rational,(d.tracks i).1]

theorem bounded (i : I) (xs : Batch A) :
    |score (fun w => d.f w i) xs| ≤ (L:ℤ)*letters xs := by
  induction xs with
  | nil => simp [score,letters]
  | cons w xs ih =>
    change |d.f w i + score _ xs| ≤ (L:ℤ)*((w.length + letters xs : ℕ) : ℤ)
    rw [Int.natCast_add,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (d.bound i w) ih)

/-- The persistent control is the state in the incomplete row. -/
abbrev Control := (i : I) → d.Q i

def ctrl (x : Stream A) : d.Control := fun i => (d.c i).state (scan x).2

def move (s : d.Control) : Option A → d.Control
  | none => fun i => (d.c i).start
  | some a => fun i => (d.c i).step (s i) a

def delta (s : d.Control) (i : I) : Option A → ℤ
  | none => 0
  | some a => (d.c i).increment (s i) a

theorem ctrl_push (x : Stream A) (a : Option A) :
    d.ctrl (x++[a]) = d.move (d.ctrl x) a := by
  funext i
  cases a <;> simp [ctrl,move,scan_push,emit,Controller.push]
  rfl

def total (x : Stream A) (i : I) := score (fun w => d.f w i) (rows x)

theorem total_push (x : Stream A) (a : Option A) (i : I) :
    d.total (x++[a]) i = d.total x i + d.delta (d.ctrl x) i a := by
  cases a
  · simp [total,rows,scan_push,emit,score_add,score,delta,(d.tracks i).1]
  · rename_i a
    have h := (d.tracks i).2 (scan x).2 a
    simp [total,rows,scan_push,emit,score,delta,ctrl,h,add_assoc]

def spanWidth (L N K : ℕ) := width (L*N) (max K 1)

abbrev State (N K : ℕ) := d.Control × (Fin (rho d.target K) → Fin (spanWidth L N K))

def saveAt (N K : ℕ) (index : Fin (rho d.target K) → I) (x : Stream A) : d.State N K :=
  (d.ctrl x,fun j => save (L*N) (max K 1) (d.total x (index j)))

def step (N K : ℕ) (index : Fin (rho d.target K) → I) (s : d.State N K) (a : Option A) :
    d.State N K :=
  (d.move s.1 a,fun j => update (E:=L*N) (K:=max K 1) (s.2 j) (d.delta s.1 (index j) a))

theorem online (index : Fin (rho d.target K) → I) (x : Stream A) :
    x.foldl (d.step N K index) (d.saveAt N K index []) = d.saveAt N K index x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    rw [List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,step,saveAt,ctrl_push,update_save,total_push]

variable [Fintype A]

def center (K : ℕ) (i : I) (t : Table A) :=
  if K = 0 then 0 else numerator (fun w => d.f w i) K t

theorem coordinate_read (i : I) (x : Stream A) (len : x.length ≤ N) :
    read (L*N) (max K 1) (d.center K i (pooled K (rows x)))
      (save (L*N) (max K 1) (d.total x i)) = d.total x i := by
  by_cases h : K = 0
  · subst K
    apply exact_read (by decide)
    simp only [center,if_true,max_eq_right (Nat.zero_le _),Int.natCast_one,one_mul,sub_zero,
      Int.natCast_mul]
    exact (d.bounded i _).trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((letters_bound x).trans len)) (Int.ofNat_nonneg _))
  · rw [center,if_neg h,max_eq_left (by omega : 1 ≤ K)]
    exact pooled_read _ (d.tracks i).1 (d.defect i) (Nat.pos_of_ne_zero h) _ len

variable [Fintype I]

omit [Fintype I] in
theorem same {x y : Stream A} (lx : x.length ≤ N) (ly : y.length ≤ N)
    (ht : pooled K (rows x) = pooled K (rows y))
    (index : Fin (rho d.target K) → I)
    (ok : ∀ v ∈ tailSpace d.target K, (∀ i, v (index i) = 0) → v = 0)
    (hs : d.saveAt N K index x = d.saveAt N K index y) :
    score d.target (rows x) = score d.target (rows y) := by
  apply sub_eq_zero.mp
  apply ok _ (same_table d.target d.zero ht)
  intro j
  have h := congrFun (congrArg Prod.snd hs) j
  have e : d.total x (index j) = d.total y (index j) := by
    rw [← d.coordinate_read (K:=K) _ _ lx,← d.coordinate_read (K:=K) _ _ ly,ht]
    exact congrArg (read (L*N) (max K 1) _) h
  rw [Pi.sub_apply,sub_eq_zero,target,coordinate d.f (rows x),coordinate d.f (rows y)]
  exact congrArg (fun a : ℤ => (a : ℚ)) e

theorem upper (N K : ℕ) :
    ∃ (init : d.State N K) (update : d.State N K → Option A → d.State N K)
      (decode : d.State N K → Table A → I → ℚ),
      ∀ x : Stream A, x.length ≤ N →
        decode (x.foldl update init) (pooled K (rows x)) = score d.target (rows x) := by
  obtain ⟨idx,ok⟩ := separating (tailSpace d.target K)
  let fits (s : d.State N K) (t : Table A) (x : Stream A) :=
    x.length ≤ N ∧ d.saveAt N K idx x = s ∧ pooled K (rows x) = t
  let dec (s : d.State N K) (t : Table A) :=
    if h : ∃ x, fits s t x then score d.target (rows h.choose) else 0
  refine ⟨d.saveAt N K idx [],d.step N K idx,dec,?_⟩
  intro x hx
  rw [d.online]
  have h : ∃ y, fits (d.saveAt N K idx x) (pooled K (rows x)) y := ⟨x,hx,rfl,rfl⟩
  unfold dec
  rw [dif_pos h]
  exact d.same h.choose_spec.1 hx h.choose_spec.2.2 idx ok h.choose_spec.2.1

omit [Fintype A] in
theorem state_count (N K : ℕ) :
    Fintype.card (d.State N K) =
      Fintype.card d.Control * (spanWidth L N K) ^ rho d.target K := by
  simp only [State,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

end Program
end
end SSM.Rows
#print axioms SSM.Rows.Program.online
#print axioms SSM.Rows.Program.coordinate_read
#print axioms SSM.Rows.Program.upper
#print axioms SSM.Rows.Program.state_count
