import Rewrite

/-! Two independently checkable contracts. Complete rules give exactly
the optimal number of states on every ball for an all-length machine.
Sparse rules only need to meet all large subalphabets with collisions. -/
namespace SSM.Rewriting
open SSM.Semantic SSM.Growth
open scoped Classical
variable {n : ℕ} {Y C : Type} {w : Counts n} {R : Rules n} {f : Counts n → Y}

def Unique (f : Counts n → Y) (R : Rules n) : Prop :=
  ∀ x y, Normal R x → Normal R y → Future f x y → x = y

theorem exact_classes (ok : Valid f w R) (un : Unique f R) (u v : Word n) :
    state w R u = state w R v ↔ Future f (hist u) (hist v) := by
  obtain ⟨a,b,_⟩ := stream_ok ok u
  obtain ⟨c,d,_⟩ := stream_ok ok v
  constructor
  · intro e z
    rw [b z,d z,e]
  · intro rel
    apply un _ _ a c
    intro z
    rw [← b z,← d z,rel z]

theorem exact_minimum (ok : Valid f w R) (un : Unique f R) [DecidableEq C]
    (init : C) (step : C → Fin n → C) (read : C → Y)
    (h : ∀ u : Word n, read (u.foldl step init) = f (hist u)) (N : ℕ) :
    reached (state w R) N ≤ reached (fun u => u.foldl step init) N := by
  have det (u v : Word n) (e : u.foldl step init = v.foldl step init) :
      state w R u = state w R v :=
    (exact_classes ok un u v).mpr
      (reflects_all f init step read h (u.length+v.length) u v (by omega) (by omega) e)
  obtain ⟨d,hd⟩ := decoder (fun u : Word n => u.foldl step init) (state w R) det
  exact decoded_le N d (fun u _ => hd u)

theorem normal_ball (ok : Valid f w R) (un : Unique f R) (N : ℕ) (x : Counts n) :
    x ∈ (words n N).image (state w R) ↔ Normal R x ∧ mass x ≤ N := by
  constructor
  · intro e
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp e
    exact ⟨(stream_ok ok u).1, (stream_ok ok u).2.2.1.trans ((mem_words _ _).mp hu)⟩
  · rintro ⟨normal,bound⟩
    refine Finset.mem_image.mpr ⟨realize x,(mem_words _ _).mpr ?_,?_⟩
    · rwa [realize_length]
    · obtain ⟨a,b,_⟩ := stream_ok ok (realize x)
      rw [realizes] at b
      exact (un _ _ normal a b).symm

/-- On any larger subalphabet, some rule witnesses a genuine collision.
Both sides must be supported there. -/
def Hits (R : Rules n) (k : ℕ) : Prop :=
  ∀ S : Face n, k < S.card → ∃ r ∈ R, On S r.1 ∧ On S r.2

theorem degree_certificate (ok : Valid f w R) {k : ℕ} (cover : Hits R k)
    {T : Face n} (size : T.card = k) (lower : Distinguished f T) :
    degree f = k := by
  apply le_antisymm
  · obtain ⟨S,dist,eq⟩ := attained f
    by_contra lt
    obtain ⟨r,mem,a,b⟩ := cover S (by omega)
    have same := dist _ _ a b (ok r mem).1
    have h := (ok r mem).2.2
    rw [same] at h
    exact (lt_irrefl _ h)
  · rw [← size]
    exact distinguished_le _ _ lower

def Fits (R : Rules n) (caps : Counts n) (k : ℕ) :=
  (∀ r ∈ R, r.1 ≤ caps) ∧
  ∀ S : Face n, k < S.card → ∃ r ∈ R, On S r.1

theorem sparse_fits {k : ℕ} (cover : Hits R k) {caps : Counts n}
    (h : ∀ r ∈ R, r.1 ≤ caps) : Fits R caps k := by
  refine ⟨h,?_⟩
  intro S le
  obtain ⟨r,mem,a,_⟩ := cover S le
  exact ⟨r,mem,a⟩

def high (caps x : Counts n) := Finset.univ.filter (fun i => caps i ≤ x i)

theorem large_le {x caps : Counts n} {k : ℕ} (fits : Fits R caps k)
    (normal : Normal R x) : (high caps x).card ≤ k := by
  by_contra! h
  obtain ⟨r,mem,onS⟩ := fits.2 _ h
  apply normal r mem
  intro i
  by_cases hi : i ∈ high caps x
  · exact (fits.1 r mem i).trans (Finset.mem_filter.mp hi).2
  · rw [onS i hi]
    exact Nat.zero_le _

/-- Bound the number of normal states by an explicit finite alphabet
of capped coordinates times a box of k unbounded coordinates. -/
theorem state_upper (ok : Valid f w R) {caps : Counts n} {k : ℕ}
    (fits : Fits R caps k) (N : ℕ) :
    reached (state w R) N ≤ (∏ i, (caps i+1)) * (N+1)^k := by
  let Small := ∀ i, Fin (caps i+1)
  let Key := Small × (Fin k → Fin (N+1))
  let W := (words n N).image (state w R)
  let S (x : W) := high caps x.val
  have info (x : W) : Normal R x.val ∧ mass x.val ≤ N := by
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp x.property
    rw [← e]
    exact ⟨(stream_ok ok u).1,(stream_ok ok u).2.2.1.trans ((mem_words _ _).mp hu)⟩
  have ex (T : Face n) (h : T.card ≤ k) : Nonempty (↥T ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using h
  let pick (T : Face n) (h : T.card ≤ k) := Classical.choice (ex T h)
  let e (x : W) := pick (S x) (large_le fits (info x).1)
  let small (x : W) : Small :=
    fun i => ⟨min (x.val i) (caps i),Nat.lt_succ_of_le (min_le_right _ _)⟩
  have bound (x : W) (i) : x.val i < N+1 := Nat.lt_succ_of_le
    ((Finset.single_le_sum (f:=x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (info x).2)
  let big (x : W) : Fin k → Fin (N+1) := Function.extend (e x)
    (fun i => ⟨x.val i.val,bound x _⟩) (fun _ => 0)
  have atBig (x : W) (i : S x) : (big x (e x i)).val = x.val i.val := by
    simp only [big,(e x).injective.extend_apply]
  let code (x : W) : Key := (small x,big x)
  have inj : Function.Injective code := by
    intro x y eq
    obtain ⟨sm,bg⟩ := Prod.mk.inj eq
    have cap (i) : min (x.val i) (caps i) = min (y.val i) (caps i) :=
      congrArg Fin.val (congrFun sm i)
    have same : S x = S y := by
      ext i
      simp only [S,high,Finset.mem_filter,Finset.mem_univ,true_and]
      have := cap i
      omega
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S x
    · have hy : i ∈ S y := same ▸ h
      have move (A D : Face n) (same : A = D) (ha : A.card ≤ k)
          (hd : D.card ≤ k) (ia : i ∈ A) (id' : i ∈ D) :
          pick A ha ⟨i,ia⟩ = pick D hd ⟨i,id'⟩ := by subst D; rfl
      have pos : e x ⟨i,h⟩ = e y ⟨i,hy⟩ := move _ _ same
        (large_le fits (info x).1) (large_le fits (info y).1) h hy
      have cmp := atBig x ⟨i,h⟩
      rw [bg,pos,atBig] at cmp
      exact cmp.symm
    · simp only [S,high,Finset.mem_filter,Finset.mem_univ,true_and] at h
      have := cap i
      omega
  have sub := Fintype.card_le_of_injective code inj
  simpa only [Key,Small,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_coe,Finset.prod_const,Finset.card_univ] using sub

theorem degree_le (ok : Valid f w R) {caps : Counts n} {k : ℕ}
    (fits : Fits R caps k) : degree f ≤ k := by
  let N := overhead f * (∏ i, (caps i+1))
  have lower := all_length_lower f 0 (update w R) f (correct ok) N
  have both := lower.trans (Nat.mul_le_mul_left _ (state_upper ok fits N))
  rw [← mul_assoc] at both
  by_contra! lt
  have bad := (Nat.pow_le_pow_right (Nat.succ_pos N) lt).trans both
  rw [pow_succ,mul_comm] at bad
  exact (Nat.not_succ_le_self N) (Nat.le_of_mul_le_mul_right bad (pow_pos (Nat.succ_pos _) _))

end SSM.Rewriting
#print axioms SSM.Rewriting.exact_minimum
#print axioms SSM.Rewriting.degree_certificate
#print axioms SSM.Rewriting.state_upper
#print axioms SSM.Rewriting.degree_le
