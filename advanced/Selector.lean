import BooleanHistories

/-! One bounded selector can expose any finite list of support tests
without changing the polynomial exponent or constraining the new column. -/
namespace SSM.Selector
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests
variable {m n k : ℕ}
variable (g : Counts n → Bool) (D : Fin m → Face n)

def front {R : Type} (x : Fin (n+1) → R) : Fin n → R := fun i => x i.castSucc

def plug {R : Type} (x : Fin n → R) (r : R) : Fin (n+1) → R :=
  Fin.lastCases (motive:=fun _ => R) r x

@[simp] theorem last {R : Type} (x : Fin n → R) (r : R) :
    plug x r (Fin.last n) = r := Fin.lastCases_last

@[simp] theorem prev {R : Type} (x : Fin n → R) (r : R) (i : Fin n) :
    plug x r i.castSucc = x i := Fin.lastCases_castSucc i

@[simp] theorem front_plug {R : Type} (x : Fin n → R) (r : R) :
    front (plug x r) = x := funext (prev x r)

theorem recover {R : Type} (x : Fin (n+1) → R) :
    plug (front x) (x (Fin.last n)) = x := by
  funext i
  induction i using Fin.lastCases with
  | last => exact last _ _
  | cast i => exact prev _ _ i

theorem plug_add (x y : Counts n) (r s : ℕ) :
    plug x r + plug y s = plug (x+y) (r+s) := by
  funext i
  induction i using Fin.lastCases <;> simp

def ask (x : Counts (n+1)) : Bool :=
  if x (Fin.last n) = 0 then g (front x)
  else decide (∃ i, x (Fin.last n) = (i : Fin m).val + 1 ∧
    ∀ j, j ∉ D i → front x j = 0)

theorem basic (x : Counts n) : ask g D (plug x 0) = g x := by simp [ask]

theorem request (x : Counts n) (i : Fin m) :
    ask g D (plug x (i.val+1)) = true ↔ On (D i) x := by
  simp [ask,On,Fin.val_inj]

theorem expired (x : Counts (n+1)) (hi : m < x (Fin.last n)) : ask g D x = false := by
  rw [ask,if_neg (by omega),decide_eq_false_iff_not]
  rintro ⟨i,e,_⟩
  omega

theorem future (x y : Counts n) :
    Future (ask g D) (plug x 0) (plug y 0) ↔
      Future g x y ∧ ∀ i, (On (D i) x ↔ On (D i) y) := by
  constructor
  · intro h
    constructor
    · intro z
      simpa only [plug_add,zero_add,basic] using h (plug z 0)
    · intro i
      have e := h (plug 0 (i.val+1))
      rw [plug_add,plug_add,add_zero,add_zero,zero_add,Bool.eq_iff_iff,request,request] at e
      exact e
  · rintro ⟨rel,guards⟩ z
    rw [← recover z,plug_add,plug_add,zero_add]
    by_cases h : z (Fin.last n) = 0
    · rw [h,basic,basic,rel]
    · rw [Bool.eq_iff_iff]
      simp only [ask,last,h,if_false,front_plug,decide_eq_true_eq]
      apply exists_congr
      intro i
      change (_ ∧ On (D i) (x+front z)) ↔ (_ ∧ On (D i) (y+front z))
      rw [on_add,on_add,guards i]

def liftFace (S : Face n) := S.image Fin.castSucc

theorem old {i : Fin n} {S : Face n} : i.castSucc ∈ liftFace S ↔ i ∈ S := by
  simp [liftFace]

theorem out (S : Face n) : Fin.last n ∉ liftFace S := by
  simp [liftFace,Fin.castSucc_ne_last]

theorem lift_on {R : Type} [Zero R] (S : Face n) (x : Fin (n+1) → R) :
    On (liftFace S) x ↔ On S (front x) ∧ x (Fin.last n) = 0 := by
  constructor
  · exact fun h => ⟨fun i hi => h _ (mt old.mp hi),h _ (out S)⟩
  · rintro ⟨hx,e⟩ i hi
    induction i using Fin.lastCases with
    | last => exact e
    | cast i => exact hx i (mt old.mpr hi)

theorem lift_eq {R : Type} [Zero R] {S : Face n} {x : Fin (n+1) → R}
    (h : On (liftFace S) x) : plug (front x) 0 = x := by
  have e := recover x
  rwa [(lift_on S x).mp h |>.2] at e

theorem ordinary {T : Face (n+1)} (h : Fin.last n ∉ T) : ∃ S : Face n, liftFace S = T := by
  refine ⟨Finset.univ.filter (fun i : Fin n => i.castSucc ∈ T),?_⟩
  ext i
  induction i using Fin.lastCases with
  | last => simp only [h,out]
  | cast i => simp only [old,Finset.mem_filter,Finset.mem_univ,true_and]

def addZero : Counter n (n+1) :=
  LinearMap.pi fun i => Fin.lastCases (motive:=fun _ => Space n →ₗ[ℚ] ℚ)
    0 (fun j => LinearMap.proj j) i

def drop : Counter (n+1) n := LinearMap.pi fun j => LinearMap.proj j.castSucc

theorem add_apply (v : Space n) : addZero v = plug v 0 := by
  funext j
  induction j using Fin.lastCases <;> simp [addZero]

theorem drop_add (v : Space n) : drop (addZero v) = v := by
  rw [add_apply]
  exact front_plug _ _

theorem add_vec (x : Counts n) : addZero (vec x) = vec (plug x 0) := by
  rw [add_apply]
  funext j
  induction j using Fin.lastCases <;> simp [vec]

theorem to_hidden (S : Face n) {v : Space (n+1)}
    (h : v ∈ hidden (ask g D) (liftFace S)) : drop v ∈ hidden g S := by
  induction h using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨x,y,hx,hy,rel,rfl⟩ := hd
    have eq := (future g D (front x) (front y)).mp
      (by rw [lift_eq hx,lift_eq hy]; exact rel)
    rw [map_sub]
    exact Submodule.subset_span ⟨front x,front y,((lift_on S _).mp hx).1,
      ((lift_on S _).mp hy).1,eq.1,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem of_hidden (S : Face n) {v : Space n} (h : v ∈ hidden g S) :
    addZero v ∈ hidden (ask g D) (liftFace S) := by
  induction h using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨x,y,hx,hy,rel,rfl⟩ := hd
    let w : Counts n := fun j => if j ∈ S then 1 else 0
    have a : supp (x+w) = S := pad_support hx
    have b : supp (y+w) = S := pad_support hy
    have c (u : Counts n) (e : supp u = S) : On (liftFace S) (plug u 0) := by
      rw [lift_on,front_plug,last]
      exact ⟨on_iff.mpr e.le,rfl⟩
    rw [← add_sub_add_right_eq_sub (vec x) (vec y) (vec w),← vec_add,← vec_add,
      map_sub,add_vec,add_vec]
    apply Submodule.subset_span
    refine ⟨_,_,c _ a,c _ b,(future _ _ _ _).mpr ⟨extend _ rel w,?_⟩,rfl⟩
    intro i
    rw [on_iff,on_iff,a,b]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem all_hidden {T : Face (n+1)} (lastIn : Fin.last n ∈ T)
    (v : Space (n+1)) (hv : On T v) : v ∈ hidden (ask g D) T := by
  obtain ⟨b,x,y,hb,hx,hy,e⟩ := rational_difference T v hv
  apply ((hidden (ask g D) T).smul_mem_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
  let w : Counts (n+1) := Pi.single (Fin.last n) (m+1)
  have hw : On T w := SSM.BooleanTable.unit_on lastIn _
  have dead (u z : Counts (n+1)) : ask g D (u+w+z) = false := by
    apply expired
    simp only [w,Pi.add_apply,Pi.single_eq_same]
    omega
  apply Submodule.subset_span
  refine ⟨x+w,y+w,(on_add _ _ _).mpr ⟨hx,hw⟩,(on_add _ _ _).mpr ⟨hy,hw⟩,
    fun z => (dead x z).trans (dead y z).symm,?_⟩
  rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]

/-- The column at the selector may be arbitrary. -/
theorem online (B : Counter (n+1) k) :
    Online (ask g D) B ↔ Online g (B.comp addZero) := by
  rw [online_iff,online_iff]
  constructor
  · intro adm S v hv e
    have onS : On (liftFace S) (addZero v) := by
      rw [lift_on,add_apply,front_plug,last]
      exact ⟨hv,rfl⟩
    simpa only [drop_add] using to_hidden g D S (adm _ _ onS e)
  · intro adm T v hv e
    by_cases h : Fin.last n ∈ T
    · exact all_hidden g D h _ hv
    obtain ⟨S,rfl⟩ := ordinary h
    have eq : addZero (front v) = v := (add_apply _).trans (lift_eq hv)
    have ker : (B.comp addZero) (front v) = 0 := by rw [LinearMap.comp_apply,eq,e]
    exact eq ▸ of_hidden g D S (adm S (front v) ((lift_on S v).mp hv).1 ker)

theorem lift_dist (S : Face n) :
    Distinguished (ask g D) (liftFace S) ↔ Distinguished g S := by
  rw [distinguished_iff,distinguished_iff]
  constructor
  · intro bot
    apply bot_unique
    intro v hv
    have h := of_hidden g D S hv
    rw [bot,Submodule.mem_bot] at h
    rw [Submodule.mem_bot,← drop_add v,h,map_zero]
  · intro bot
    apply bot_unique
    intro v hv
    have h := to_hidden g D S hv
    rw [bot,Submodule.mem_bot] at h
    change front v = 0 at h
    rw [Submodule.mem_bot,← lift_eq (hidden_on _ hv),← add_apply,h,map_zero]

theorem same_degree : degree (ask g D) = degree g := by
  have card (S : Face n) : (liftFace S).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)
  apply le_antisymm
  · obtain ⟨T,good,e⟩ := attained (ask g D)
    have off : Fin.last n ∉ T := by
      intro hi
      have h := all_hidden g D hi _ (SSM.BooleanTable.unit_on hi (1:ℚ))
      rw [(distinguished_iff _ _).mp good,Submodule.mem_bot] at h
      have bad := congrFun h (Fin.last n)
      simp at bad
    obtain ⟨S,rfl⟩ := ordinary off
    rw [← e,card]
    exact distinguished_le _ _ ((lift_dist g D S).mp good)
  · obtain ⟨S,good,e⟩ := attained g
    rw [← e,← card]
    exact distinguished_le _ _ ((lift_dist g D S).mpr good)

end SSM.Selector
#print axioms SSM.Selector.future
#print axioms SSM.Selector.online
#print axioms SSM.Selector.same_degree
