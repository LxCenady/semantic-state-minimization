import Distinguished

/-! A realization with degree(f) rational registers. The finite label alone
selects an affine update. Repeated writes on the same face are translations. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical
open SSM.Adaptive SSM.Growth
variable {n m k : ℕ} {Y : Type}

/-- Compress the image of a matrix, padding with zero coordinates. -/
theorem compress (M : Matrix (Fin m) (Fin n) ℚ) (le : M.rank ≤ k) :
    ∃ A : Counter n k, ∀ v, A v = 0 ↔ M.mulVecLin v = 0 := by
  let H := LinearMap.range M.mulVecLin
  let b := Module.finBasis ℚ H
  let pad : H →ₗ[ℚ] Space k :=
    LinearMap.pi fun i : Fin k =>
      if h : i.val < M.rank then b.coord ⟨i.val,h⟩ else 0
  have inj : Function.Injective pad := by
    intro x y e
    apply b.ext_elem_iff.mpr
    intro i
    have hi : i.val < M.rank := i.isLt
    have h := congrFun e (⟨i.val,hi.trans_le le⟩ : Fin k)
    simpa only [pad,LinearMap.pi_apply,dif_pos hi,Basis.coord_apply,Fin.eta] using h
  refine ⟨pad.comp M.mulVecLin.rangeRestrict,fun v => ?_⟩
  rw [LinearMap.comp_apply,← map_zero pad,inj.eq_iff]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

/-- On a face, factor one observation through a finer one. -/
theorem factor_on (S : Face n) (A B : Counter n k)
    (h : ∀ v, On S v → A v = 0 → B v = 0) :
    ∃ L : Counter k k, ∀ v, On S v → L (A v) = B v := by
  let mask : Counter n n := LinearMap.pi fun i : Fin n =>
    if i ∈ S then LinearMap.proj i else 0
  have inside (v) : On S (mask v) := by
    intro i hi
    simp [mask,hi]
  have fix (v) (hv : On S v) : mask v = v := by
    ext i
    by_cases hi : i ∈ S
    · simp [mask,hi]
    · simp [mask,hi,hv i hi]
  let a := A.comp mask
  let b := B.comp mask
  obtain ⟨s,hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (b.comp s)
  refine ⟨L,fun v hv => ?_⟩
  have ha : a (s (a.rangeRestrict v)) = a v :=
    congrArg Subtype.val (LinearMap.congr_fun hs (a.rangeRestrict v))
  have hz : b (s (a.rangeRestrict v) - v) = 0 :=
    h _ (inside _) (show a (s (a.rangeRestrict v) - v) = 0 by rw [map_sub,ha,sub_self])
  have eq : L (a v) = b (s (a.rangeRestrict v)) := LinearMap.congr_fun hL (a.rangeRestrict v)
  rw [map_sub,sub_eq_zero] at hz
  simpa only [a,b,LinearMap.comp_apply,fix v hv] using eq.trans hz

variable (f : Counts n → Y)

def Adequate (A : Face n → Counter n k) : Prop :=
  ∀ S v, On S v → (A S v = 0 ↔ v ∈ hidden f S)

theorem face_maps : ∃ A : Face n → Counter n (degree f), Adequate f A := by
  have h (S : Face n) : (block (compile f) S).rank ≤ degree f :=
    Finset.le_sup (f:=fun T => (block (compile f) T).rank) (Finset.mem_univ S)
  choose A ha using fun S => compress _ (h S)
  exact ⟨A,fun S v hv => (ha S v).trans (block_kernel f S v hv)⟩

theorem transitions (A : Face n → Counter n k) (ha : Adequate f A) :
    ∃ L : Face n → Face n → Counter k k, (∀ S, L S S = LinearMap.id) ∧
      ∀ S T, S ⊆ T → ∀ v, On S v → L S T (A S v) = A T v := by
  have ex (S T : Face n) : ∃ L : Counter k k, (S = T → L = LinearMap.id) ∧
      (S ⊆ T → ∀ v, On S v → L (A S v) = A T v) := by
    by_cases eq : S = T
    · subst T; exact ⟨LinearMap.id,fun _ => rfl,fun _ _ _ => rfl⟩
    by_cases le : S ⊆ T
    · obtain ⟨L,hL⟩ := factor_on S (A S) (A T) (fun v hv hz =>
        (ha T v (fun i hi => hv i (fun e => hi (le e)))).mpr
          (hidden_mono f le ((ha S v hv).mp hz)))
      exact ⟨L,fun e => (eq e).elim,fun _ => hL⟩
    · exact ⟨0,fun e => (eq e).elim,fun h => (le h).elim⟩
  choose L hl using ex
  exact ⟨L,fun S => (hl S S).1 rfl,fun S T => (hl S T).2⟩

def mode (p : Policy) (l : Label p n) :=
  Finset.univ.filter fun i => (l i).1.val = p.bound

theorem mode_label (p : Policy) (x : Counts n) : mode p (label p x) = large p x := by
  ext i
  simp only [mode,label,large,Finset.mem_filter,min_eq_right_iff]

abbrev Config (p : Policy) (n k : ℕ) := Label p n × Space k

def encode (p : Policy) (A : Face n → Counter n k) (x : Counts n) : Config p n k :=
  (label p x,A (large p x) (vec (tailCounts p x)))

/-- The matrix and the translation are selected by finite information only. -/
def regStep (p : Policy) (A : Face n → Counter n k)
    (L : Face n → Face n → Counter k k) (s : Config p n k) (a : Fin n) : Config p n k :=
  let l := advance p s.1 (hist [a])
  let T := mode p l
  (l, L (mode p s.1) T s.2 +
    if (s.1 a).1.val = p.bound then A T (vec (hist [a])) else 0)

theorem encode_step (p : Policy) (A : Face n → Counter n k)
    (L : Face n → Face n → Counter k k)
    (hl : ∀ S T, S ⊆ T → ∀ v, On S v → L S T (A S v) = A T v)
    (x : Counts n) (a : Fin n) :
    regStep p A L (encode p A x) a = encode p A (x+hist [a]) := by
  have ht : On (large p x) (vec (tailCounts p x)) :=
    fun i hi => by simp [vec,tail_on p x i hi]
  simp only [regStep,encode,label_update,mode_label,hl _ _ (large_mono p x _) _ ht,tail_tick]
  split <;> simp only [vec_add,map_add,add_zero]

theorem encode_fold (p : Policy) (A : Face n → Counter n k)
    (L : Face n → Face n → Counter k k)
    (hl : ∀ S T, S ⊆ T → ∀ v, On S v → L S T (A S v) = A T v)
    (w : Word n) :
    w.foldl (regStep p A L) (encode p A 0) = encode p A (hist w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [List.foldl_append,ih,hist_append,← encode_step p A L hl]
    rfl

theorem encode_read (p : Policy) (hp : SoundPolicy f p)
    (A : Face n → Counter n k) (ha : Adequate f A) :
    ∃ d : Config p n k → Y, ∀ x, d (encode p A x) = f x := by
  apply decoder _ _
  intro x y h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [← large_eq a] at b
  have zero : A (large p x) (vec x - vec y) = 0 := by
    rw [← tail_delta a,map_sub,b,sub_self]
  have hv := (ha _ _ (label_support a)).mp zero
  simpa using hp x y a hv 0

theorem packed_determines (p : Policy) (A : Face n → Counter n k) (ha : Adequate f A) :
    ∃ d : Packed p (rows n) n → Config p n k,
      ∀ x, d (packed (compile f) p x) = encode p A x := by
  apply decoder _ _
  intro x y h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  have hy : On (large p x) (tailCounts p y) := by rw [large_eq a]; exact tail_on _ _
  have hv := table_detects f (tail_on p x) hy b
  rw [tail_delta a] at hv
  have zero := (ha _ _ (label_support a)).mpr hv
  rw [← tail_delta a,map_sub,sub_eq_zero] at zero
  exact Prod.ext a (zero.trans (by rw [large_eq a]; rfl))

/-- The same degree bounding arbitrary deterministic encoders is achieved
by a finite controller and exactly that many rational registers. On each
unchanged face the linear part is the identity. Readout may be arbitrary. -/
theorem affine_realization :
    ∃ (p : Policy) (A : Face n → Counter n (degree f))
      (L : Face n → Face n → Counter (degree f) (degree f))
      (d : Config p n (degree f) → Y) (C : ℕ),
      let state := fun w : Word n => w.foldl (regStep p A L) (encode p A 0)
      (∀ S, L S S = LinearMap.id) ∧
      (∀ w, state w = encode p A (hist w) ∧ d (state w) = f (hist w)) ∧
      ∀ N, reached state N ≤ C*(N+1)^degree f := by
  obtain ⟨p,hp⟩ := policy_exists f
  obtain ⟨A,ha⟩ := face_maps f
  obtain ⟨L,ident,hl⟩ := transitions f A ha
  obtain ⟨d,hd⟩ := encode_read f p hp A ha
  obtain ⟨decode,how⟩ := packed_determines f p A ha
  obtain ⟨C,hC⟩ := adaptive_upper (compile f)
  refine ⟨p,A,L,d,Fintype.card (Label p n)*C,ident,?_,?_⟩
  · intro w
    simp only [encode_fold p A L hl,hd,and_self]
  · intro N
    rw [mul_assoc]
    refine le_trans ?_ ((pack_bound (compile f) p N).trans (Nat.mul_le_mul_left _ (hC N)))
    exact decoded_le N decode (fun w _ => by rw [pack_fold,how,encode_fold p A L hl])

end
end SSM.Semantic
#print axioms SSM.Semantic.affine_realization
