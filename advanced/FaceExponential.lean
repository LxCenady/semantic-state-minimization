import FaceMinimalExample

/-! An exact exponential separation in the number of rows required by
two representations of a count query on the same alphabet. -/
namespace SSM.FaceExponential
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests SSM.FaceMinimal
open SSM.FaceMinimalExample (identityTable identity_iff row_map)
variable {n m w : ℕ} [NeZero n]

/-- The default at the empty face is never used by the large-support branch. -/
def first (S : Face n) : Fin n := if h : S.Nonempty then S.min' h else 0

theorem first_mem {S : Face n} (h : S.Nonempty) : first S ∈ S := by
  rw [first,dif_pos h]
  exact Finset.min'_mem _ _

theorem first_le {S : Face n} {j : Fin n} (hj : j ∈ S) : first S ≤ j := by
  rw [first,dif_pos (show S.Nonempty from ⟨j,hj⟩)]
  exact S.min'_le j hj

theorem first_same {S T : Face n} (sub : S ⊆ T) (h : first T ∈ S) :
    first T = first S :=
  le_antisymm (first_le (sub (first_mem ⟨_,h⟩))) (first_le h)

def observeAt (k : ℕ) (x : Counts n) : Counts n ⊕ (Fin n × ℕ) :=
  if (supp x).card ≤ k then .inl x else .inr (first (supp x),x (first (supp x)))

variable {k : ℕ}

theorem sparse_hidden {S : Face n} (h : S.card ≤ k) :
    hidden (observeAt k) S = ⊥ := by
  apply (distinguished_iff _ _).mp
  intro x y hx hy e
  have sx := (Finset.card_le_card (on_iff.mp hx)).trans h
  have sy := (Finset.card_le_card (on_iff.mp hy)).trans h
  simpa only [add_zero,observeAt,if_pos sx,if_pos sy,Sum.inl.injEq] using e 0

theorem future_on_dense {S : Face n} (h : k < S.card) {x y : Counts n}
    (hx : supp x = S) (hy : supp y = S) (same : x (first S) = y (first S)) :
    Future (observeAt k) x y := by
  intro z
  have union (u : Counts n) : supp (u+z) = supp u ∪ supp z := by
    ext j
    simp [supp]
    tauto
  have ex : supp (x+z) = S ∪ supp z := by rw [union,hx]
  have ey : supp (y+z) = S ∪ supp z := by rw [union,hy]
  have sub : S ⊆ S ∪ supp z := Finset.subset_union_left
  have big := h.trans_le (Finset.card_le_card sub)
  rw [observeAt,observeAt,ex,ey,if_neg (not_le.mpr big),if_neg (not_le.mpr big)]
  by_cases a : first (S ∪ supp z) ∈ S
  · rw [first_same sub a,Pi.add_apply,Pi.add_apply,same]
  · have ox := on_iff.mpr hx.le
    have oy := on_iff.mpr hy.le
    rw [Pi.add_apply,Pi.add_apply,ox _ a,oy _ a]

theorem dense_hidden {S : Face n} (h : k < S.card) (v : Space n) :
    v ∈ hidden (observeAt k) S ↔ On S v ∧ v (first S) = 0 := by
  constructor
  · intro hv
    refine ⟨hidden_on _ hv,?_⟩
    induction hv using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨x,y,hx,hy,e,rfl⟩ := hd
      let u : Counts n := fun i => if i ∈ S then 1 else 0
      have ex : supp (x+u) = S := pad_support hx
      have ey : supp (y+u) = S := pad_support hy
      have eq := e u
      rw [observeAt,observeAt,ex,ey,if_neg (not_le.mpr h),if_neg (not_le.mpr h),
        Sum.inr.injEq,Prod.mk.injEq] at eq
      have g : x (first S) = y (first S) := add_right_cancel eq.2
      simp [vec,g]
    | zero => rfl
    | add _ _ _ _ a b => simp [a,b]
    | smul _ _ _ a => simp [a]
  · rintro ⟨hv,zero⟩
    obtain ⟨b,x,y,hb,hx,hy,e⟩ := rational_difference S v hv
    have same : x (first S) = y (first S) := by
      have g := congrFun e (first S)
      simpa only [Pi.smul_apply,zero,smul_zero,Pi.sub_apply,vec,sub_eq_zero,
        Nat.cast_inj] using g.symm
    let u : Counts n := fun i => if i ∈ S then 1 else 0
    have ex : supp (x+u) = S := pad_support hx
    have ey : supp (y+u) = S := pad_support hy
    have fut := future_on_dense h ex ey (by simp only [Pi.add_apply,same])
    apply ((hidden _ _).smul_mem_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
    exact Submodule.subset_span ⟨x+u,y+u,on_iff.mpr ex.le,on_iff.mpr ey.le,fut,
      by rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]⟩

theorem injective_iff (k : ℕ) (A : Counter n w) :
    Online (observeAt k) A ↔ Function.Injective A := by
  rw [online_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h v hv
    let S := Finset.univ.filter fun j => v j ≠ 0
    have onS : On S v := by
      intro j hj
      simpa [S] using hj
    have mem := h S v onS hv
    by_cases a : S.card ≤ k
    · rwa [sparse_hidden a,Submodule.mem_bot] at mem
    · have b := lt_of_not_ge a
      have hs : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt b)
      have nz := (Finset.mem_filter.mp (first_mem hs)).2
      exact False.elim (nz (((dense_hidden b v).mp mem).2))
  · intro inj S v _ hv
    rw [inj v hv]
    exact Submodule.zero_mem _

theorem map_minimum (k : ℕ) :
    IsLeast {m | ∃ P : Table m n, ∀ w, ∀ A : Counter n w,
      Online (observeAt k) A ↔ Online (readTable P) A} n := by
  refine ⟨⟨identityTable n,fun w A => (injective_iff k A).trans (identity_iff A).symm⟩,?_⟩
  rintro m ⟨P,h⟩
  have inj := (injective_iff k _).mp ((h _ _).mpr (row_map P))
  simpa [Space,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

/-- The coordinate line in the ambient dual, using the earlier family at
the full face. -/
def axis (i : Fin n) := visible (FaceMinimalExample.query i) Finset.univ

omit [NeZero n] in
theorem axis_iff (i : Fin n) (L : Test n) :
    L ∈ axis i ↔ ∀ v : Space n, v i = 0 → L v = 0 :=
  FaceMinimalExample.full_test i L

omit [NeZero n] in
theorem axis_dim (i : Fin n) : Module.finrank ℚ (axis i) = 1 :=
  FaceMinimalExample.visible_full i

theorem dense_visible {S : Face n} (h : k < S.card) :
    visible (observeAt k) S = axis (first S) := by
  have mem := first_mem (Finset.card_pos.mp (Nat.zero_lt_of_lt h))
  ext L
  rw [visible_iff,axis_iff]
  simp only [dense_hidden h,cut_on,true_and]
  simp [cut,mem]

theorem sparse_dim (hkn : k < n) {S : Face n} (h : S.card ≤ k) :
    Module.finrank ℚ (visible (observeAt k) S) = S.card := by
  have p : S ≠ Finset.univ := by
    intro e
    rw [e,Finset.card_univ,Fintype.card_fin] at h
    omega
  have eq : visible (observeAt k) S = visible (FaceMinimalExample.query (0 : Fin n)) S := by
    rw [visible,visible,sparse_hidden h,FaceMinimalExample.proper _ p]
  rw [eq,FaceMinimalExample.visible_proper _ p]

theorem need_below (hkn : k < n) {S : Face n} (h : S.card < k) :
    need (observeAt k) S = 0 := by
  have p : S ≠ Finset.univ := by
    intro e
    rw [e,Finset.card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr p)
  have low : (insert i S).card ≤ k := by rw [Finset.card_insert_of_not_mem hi]; omega
  have eq : inherited (observeAt k) S = visible (observeAt k) S := by
    apply le_antisymm (inherited_le _ _)
    intro L hL
    have le : (visible (observeAt k) (insert i S)).map (cut S).dualMap ≤
        inherited (observeAt k) S :=
      le_iSup_of_le _ (le_iSup_of_le (Finset.ssubset_insert hi) le_rfl)
    apply le
    refine ⟨L,?_,supported _ hL⟩
    apply (visible_iff _ _ _).mpr
    intro v hv
    rw [sparse_hidden low,Submodule.mem_bot] at hv
    have hz : cut S v = 0 := by
      funext j
      by_cases hj : j ∈ S
      · simpa [cut,hj] using congrFun hv j
      · simp [cut,hj]
    apply (visible_iff _ _ _).mp hL
    rw [hz]
    exact Submodule.zero_mem _
  have d := dim_split (observeAt k) S
  rw [eq] at d
  exact Nat.add_right_cancel (d.trans (Nat.zero_add _).symm)

omit [NeZero n] in
theorem axis_restrict {S : Face n} {i : Fin n} (h : i ∈ S) {L : Test n}
    (hL : L ∈ axis i) : (cut S).dualMap L = L := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.dualMap_apply,← sub_eq_zero,← map_sub]
  exact (axis_iff i L).mp hL _ (by simp [cut,h])

/-- Above the threshold all strict supersets expose just their first
coordinate. Restricting one of those tests gives the face's own first
coordinate or zero. -/
theorem inherited_line {S : Face n} (h : k ≤ S.card) :
    inherited (observeAt k) S ≤ axis (first S) := by
  refine iSup_le fun T => iSup_le fun sub => ?_
  rw [dense_visible (h.trans_lt (Finset.card_lt_card sub))]
  rintro _ ⟨L,hL,rfl⟩
  by_cases a : first T ∈ S
  · rw [axis_restrict a hL,← first_same sub.1 a]
    exact hL
  · apply (axis_iff _ _).mpr
    intro v _
    exact (axis_iff _ _).mp hL _ (by simp [cut,a])

/-- A final segment inherits nothing. Every proper extension introduces
a smaller letter outside this segment. -/
theorem inherited_tail {S : Face n} (h : k ≤ S.card) (tail : S = Finset.Ici (first S)) :
    inherited (observeAt k) S = ⊥ := by
  apply bot_unique
  refine iSup_le fun T => iSup_le fun sub => ?_
  rw [dense_visible (h.trans_lt (Finset.card_lt_card sub))]
  obtain ⟨j,hj,hn⟩ := Finset.exists_of_ssubset sub
  have out : first T ∉ S := by
    intro a
    apply hn
    rw [tail,Finset.mem_Ici]
    exact (first_le a).trans (first_le hj)
  rintro _ ⟨L,hL,rfl⟩
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro v
  exact (axis_iff _ _).mp hL _ (by simp [cut,out])

theorem inherited_other {S : Face n} (h : k ≤ S.card) (hs : S.Nonempty)
    (other : S ≠ Finset.Ici (first S)) :
    inherited (observeAt k) S = axis (first S) := by
  let T := Finset.Ici (first S)
  have sub : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hj => Finset.mem_Ici.mpr (first_le hj),other⟩
  have head : first T = first S := by
    have ht := sub.1 (first_mem hs)
    exact le_antisymm (first_le ht) (Finset.mem_Ici.mp (first_mem ⟨_,ht⟩))
  apply le_antisymm (inherited_line h)
  have le : (visible (observeAt k) T).map (cut S).dualMap ≤ inherited (observeAt k) S :=
    le_iSup_of_le _ (le_iSup_of_le sub le_rfl)
  rw [dense_visible (h.trans_lt (Finset.card_lt_card sub)),head] at le
  exact fun L hL => le ⟨L,hL,axis_restrict (first_mem hs) hL⟩

theorem need_above (hk : 0 < k) (hkn : k < n) {S : Face n} (h : k ≤ S.card) :
    need (observeAt k) S =
      (if S.card = k then k-1 else 0) + (if S = Finset.Ici (first S) then 1 else 0) := by
  have hs := Finset.card_pos.mp (hk.trans_le h)
  have d := dim_split (observeAt k) S
  have v : Module.finrank ℚ (visible (observeAt k) S) =
      if S.card = k then k else 1 := by
    split
    · next e => rw [sparse_dim hkn e.le,e]
    · next e => rw [dense_visible (lt_of_le_of_ne h (Ne.symm e)),axis_dim]
  rw [v] at d
  by_cases tail : S = Finset.Ici (first S)
  · rw [inherited_tail h tail,finrank_bot] at d
    rw [if_pos tail]
    split_ifs at * <;> omega
  · rw [inherited_other h hs tail,axis_dim] at d
    rw [if_neg tail]
    split_ifs at * <;> omega

/-- Each k-face needs k-1 rows plus one if it is a final segment.
Other faces need one row precisely for final segments of size above k. -/
theorem per_face (hk : 0 < k) (hkn : k < n) (S : Face n) :
    need (observeAt k) S =
      (if S.card = k then k-1 else 0) +
      (if k ≤ S.card ∧ S = Finset.Ici (first S) then 1 else 0) := by
  by_cases h : k ≤ S.card
  · simp only [need_above hk hkn h,h,true_and]
  · rw [need_below hkn (lt_of_not_ge h),if_neg (by omega),if_neg (fun a => h a.1),add_zero]

theorem tail_first (i : Fin n) : first (Finset.Ici i) = i := by
  have h : i ∈ Finset.Ici i := Finset.mem_Ici.mpr le_rfl
  exact le_antisymm (first_le h) (Finset.mem_Ici.mp (first_mem ⟨_,h⟩))

theorem tail_count (hk : 0 < k) (hkn : k < n) :
    (Finset.univ.filter fun S : Face n => k ≤ S.card ∧ S = Finset.Ici (first S)).card =
      n-k+1 := by
  let last : Fin n := ⟨n-k,by omega⟩
  have inj : Function.Injective (Finset.Ici : Fin n → Face n) :=
    Function.LeftInverse.injective tail_first
  have e : (Finset.univ.filter fun S : Face n => k ≤ S.card ∧ S = Finset.Ici (first S)) =
      (Finset.Iic last).image Finset.Ici := by
    ext S
    rw [Finset.mem_filter,Finset.mem_image,and_iff_right (Finset.mem_univ _)]
    constructor
    · rintro ⟨hs,e⟩
      refine ⟨first S,Finset.mem_Iic.mpr ?_,e.symm⟩
      change (first S).val ≤ n-k
      rw [e,Fin.card_Ici] at hs
      omega
    · rintro ⟨i,hi,rfl⟩
      have b := Finset.mem_Iic.mp hi
      change i.val ≤ n-k at b
      rw [Fin.card_Ici,tail_first]
      exact ⟨by omega,rfl⟩
  rw [e,Finset.card_image_of_injective _ inj,Fin.card_Iic]

theorem row_count (hk : 0 < k) (hkn : k < n) :
    budget (observeAt (n := n) k) = (k-1) * n.choose k + (n-k+1) := by
  have level : (Finset.univ.filter fun S : Face n => S.card = k) =
      Finset.univ.powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard]
  unfold budget
  simp only [per_face hk hkn,Finset.sum_add_distrib]
  rw [← Finset.sum_filter,level,Finset.sum_const,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm,
    Finset.sum_boole,tail_count hk hkn,Nat.cast_id]

theorem space_minimum (hk : 0 < k) (hkn : k < n) :
    IsLeast {m | ∃ P : Table m n, ∀ S,
      hidden (readTable P) S = hidden (observeAt k) S}
      ((k-1) * n.choose k + (n-k+1)) := by
  rw [← row_count hk hkn]
  exact exact_minimum _

/-- A direct lower bound by a power of two, without an asymptotic estimate
for the central binomial coefficient. -/
theorem exponential (hn : 6 ≤ n) (P : Table m n)
    (h : ∀ S, hidden (readTable P) S = hidden (observeAt (n/2)) S) :
    2^n ≤ 4*m := by
  have lo : (n/2-1) * n.choose (n/2) + (n-n/2+1) ≤ m :=
    (space_minimum (k := n/2) (by omega) (by omega : n/2 < n)).2 ⟨P,h⟩
  calc
    2^n = ∑ i ∈ Finset.range (n+1), n.choose i := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _ ∈ Finset.range (n+1), n.choose (n/2) :=
      Finset.sum_le_sum fun i _ => Nat.choose_le_middle i n
    _ = (n+1) * n.choose (n/2) := by simp
    _ ≤ 4 * (n/2-1) * n.choose (n/2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 4*m := by rw [mul_assoc]; omega

end
end SSM.FaceExponential
#print axioms SSM.FaceExponential.sparse_hidden
#print axioms SSM.FaceExponential.dense_hidden
#print axioms SSM.FaceExponential.injective_iff
#print axioms SSM.FaceExponential.map_minimum
#print axioms SSM.FaceExponential.per_face
#print axioms SSM.FaceExponential.space_minimum
#print axioms SSM.FaceExponential.exponential
