import AffineRegisters

/-! A one-bit priority query with an unbounded gap. Each of m levels
has a positive and a negative event. Return true exactly when the highest
occupied level has strictly more positive events. Empty and tied are false. -/
namespace SSM.Priority
noncomputable section
open scoped Classical
open SSM.Semantic
variable {m k : ℕ}

def up (i : Fin m) := Fin.castAdd m i
def down (i : Fin m) := Fin.natAdd m i
def level : Fin (m+m) → Fin m := Fin.addCases id id

theorem level_up (i : Fin m) : level (up i) = i := by simp only [level,up,Fin.addCases_left,id_eq]
theorem level_down (i : Fin m) : level (down i) = i := by simp only [level,down,Fin.addCases_right,id_eq]
theorem disjoint (i j : Fin m) : up i ≠ down j := by
  intro e
  have h : i.val = m+j.val := congrArg Fin.val e
  omega

def noHigher (x : Counts (m+m)) (i : Fin m) :=
  ∀ j : Fin (m+m), i < level j → x j = 0

def below (S : Face (m+m)) (i : Fin m) :=
  ∀ j ∈ S, level j ≤ i

def alarm (m : ℕ) (x : Counts (m+m)) : Bool :=
  decide (∃ i : Fin m, noHigher x i ∧ x (down i) < x (up i))

def margins (m : ℕ) : Counter (m+m) m :=
  LinearMap.pi fun i => (LinearMap.proj (up i) : Space (m+m) →ₗ[ℚ] ℚ) -
    (LinearMap.proj (down i) : Space (m+m) →ₗ[ℚ] ℚ)

theorem margin_val (v : Space (m+m)) (i : Fin m) :
    margins m v i = v (up i) - v (down i) := rfl

theorem below_empty {S : Face (m+m)} {i : Fin m} (b : below S i)
    {x : Counts (m+m)} (h : On S x) : noHigher x i :=
  fun j hj => h j (fun e => not_lt_of_ge (b j e) hj)

theorem noHigher_add (x z : Counts (m+m)) (i : Fin m) :
    noHigher (x+z) i ↔ noHigher x i ∧ noHigher z i := by
  simp only [noHigher,Pi.add_apply,Nat.add_eq_zero_iff,forall_and]

theorem alarm_top (x : Counts (m+m)) (i : Fin m) (h : noHigher x i)
    (active : ∃ j, level j = i ∧ x j ≠ 0) :
    alarm m x = true ↔ x (down i) < x (up i) := by
  rw [alarm,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht,win⟩
    obtain ⟨j,hj,ne⟩ := active
    have hi : i ≤ t := le_of_not_gt (fun e => ne (ht j (by rwa [hj])))
    have he : t ≤ i := le_of_not_gt fun e => by
      have hz := h (up t) (by rwa [level_up])
      omega
    exact (le_antisymm he hi) ▸ win
  · exact fun e => ⟨i,h,e⟩

/-- Balance the second prefix at i, forcing that level to be active even
when it was absent from both prefixes. -/
theorem test_margin {x y : Counts (m+m)} {i : Fin m}
    (hx : noHigher x i) (hy : noHigher y i) (rel : Future (alarm m) x y) :
    x (up i) + y (down i) ≤ x (down i) + y (up i) := by
  let z : Counts (m+m) := fun j =>
    if j = up i then y (down i)+1 else if j = down i then y (up i)+1 else 0
  have zp : z (up i) = y (down i)+1 := by simp [z]
  have zn : z (down i) = y (up i)+1 := by simp [z,Ne.symm (disjoint i i)]
  have hz : noHigher z i := by
    intro j hj
    have p : j ≠ up i := by rintro rfl; simp [level_up] at hj
    have q : j ≠ down i := by rintro rfl; simp [level_down] at hj
    simp [z,p,q]
  have atTop (t : Counts (m+m)) (ht : noHigher t i) :
      alarm m (t+z) = true ↔ t (down i)+y (up i)+1 < t (up i)+y (down i)+1 := by
    rw [alarm_top _ i ((noHigher_add _ _ _).mpr ⟨ht,hz⟩)
      ⟨up i,level_up _,by simp [zp]⟩]
    simp only [Pi.add_apply,zp,zn,add_assoc]
  have a := atTop x hx
  rw [rel z,atTop y hy] at a
  omega

theorem hidden_margin {S : Face (m+m)} {i : Fin m} (b : below S i)
    {v : Space (m+m)} (h : v ∈ hidden (alarm m) S) : margins m v i = 0 := by
  induction h using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨x,y,hx,hy,eq,rfl⟩ := hd
    have a := test_margin (below_empty b hx) (below_empty b hy) eq
    have c := test_margin (below_empty b hy) (below_empty b hx) (fun z => (eq z).symm)
    have e : (x (up i):ℚ) + y (down i) = (x (down i):ℚ) + y (up i) := by
      exact_mod_cast (show x (up i) + y (down i) = x (down i) + y (up i) by omega)
    simp only [margin_val,Pi.sub_apply,vec]
    linarith
  | zero => simp
  | add _ _ _ _ ih jh => simp [map_add,ih,jh]
  | smul _ _ _ ih => simp [map_smul,ih]


theorem peak {S : Face (m+m)} (hne : S.Nonempty) :
    ∃ i, below S i ∧ ∃ j ∈ S, level j = i := by
  let b := hne.image level
  exact ⟨_,fun j h => Finset.le_max' (S.image level) _ (Finset.mem_image_of_mem _ h),
    Finset.mem_image.mp (Finset.max'_mem _ b)⟩

/-- Once the highest occupied level agrees, all suffixes see just its margin. -/
theorem same_top {x y : Counts (m+m)} {i : Fin m}
    (hx : noHigher x i) (hy : noHigher y i)
    (active : ∃ j, level j = i ∧ x j ≠ 0 ∧ y j ≠ 0)
    (eq : margins m (vec x) i = margins m (vec y) i) :
    Future (alarm m) x y := by
  obtain ⟨j,hj,xj,yj⟩ := active
  intro z
  apply (show ∀ a b : Bool, (a = true ↔ b = true) → a = b by decide)
  rw [alarm,alarm,decide_eq_true_eq,decide_eq_true_eq]
  apply exists_congr
  intro t
  rw [noHigher_add,noHigher_add]
  rcases lt_trichotomy t i with lo | rfl | hi
  · have nx : ¬ noHigher x t := fun h => xj (h j (by rwa [hj]))
    have ny : ¬ noHigher y t := fun h => yj (h j (by rwa [hj]))
    simp [nx,ny]
  · simp only [margin_val,vec] at eq
    have bal : x (up t) + y (down t) = y (up t) + x (down t) := by
      exact_mod_cast sub_eq_sub_iff_add_eq_add.mp eq
    simp only [hx,hy,Pi.add_apply,true_and]
    exact and_congr_right fun _ => by omega
  · have ax : noHigher x t := fun l h => hx l (lt_trans hi h)
    have ay : noHigher y t := fun l h => hy l (lt_trans hi h)
    have a : i < level (up t) := by rwa [level_up]
    have b : i < level (down t) := by rwa [level_down]
    simp [ax,ay,hx _ a,hx _ b,hy _ a,hy _ b]

theorem invisible {S : Face (m+m)} {i : Fin m} (b : below S i)
    (top : ∃ j ∈ S, level j = i) {v : Space (m+m)} (onS : On S v)
    (eq : margins m v i = 0) : v ∈ hidden (alarm m) S := by
  obtain ⟨j,hj,lv⟩ := top
  obtain ⟨d,x,y,hd,hx,hy,e⟩ := rational_difference S v onS
  apply ((hidden (alarm m) S).smul_mem_iff (by exact_mod_cast hd : (d:ℚ) ≠ 0)).mp
  let t : Counts (m+m) := fun l => if l ∈ S then 1 else 0
  have ax : On S (x+t) := on_iff.mpr (by change supp (_ + (fun l => if l ∈ S then 1 else 0)) ⊆ S; rw [pad_support hx])
  have ay : On S (y+t) := on_iff.mpr (by change supp (_ + (fun l => if l ∈ S then 1 else 0)) ⊆ S; rw [pad_support hy])
  have delta : vec (x+t) - vec (y+t) = (d:ℚ) • v := by
    rw [vec_add,vec_add,e]
    abel
  apply Submodule.subset_span
  refine ⟨x+t,y+t,ax,ay,same_top (below_empty b ax) (below_empty b ay)
    ⟨j,lv,by simp [t,hj],by simp [t,hj]⟩ ?_,delta.symm⟩
  rw [← sub_eq_zero,← Pi.sub_apply,← map_sub,delta,map_smul,Pi.smul_apply,eq,smul_zero]

theorem margins_online (m : ℕ) : Online (alarm m) (margins m) := by
  apply (online_iff _ _).mpr
  intro S v hv he
  by_cases h : S.Nonempty
  · obtain ⟨i,b,top⟩ := peak h
    exact invisible b top hv (by rw [he]; rfl)
  · have zero : v = 0 := funext fun j => hv j (fun e => h ⟨j,e⟩)
    rw [zero]
    exact Submodule.zero_mem _


/-- Put a vector on the positive half of the alphabet. -/
def positives (m : ℕ) : Counter m (m+m) :=
  LinearMap.pi fun j => Fin.addCases (motive := fun _ => Space m →ₗ[ℚ] ℚ)
    (fun i => LinearMap.proj i) (fun _ => 0) j

theorem pos_up (v : Space m) (i : Fin m) : positives m v (up i) = v i := by
  simp only [positives,LinearMap.pi_apply,up,Fin.addCases_left,LinearMap.proj_apply]

theorem pos_down (v : Space m) (i : Fin m) : positives m v (down i) = 0 := by
  simp only [positives,LinearMap.pi_apply,down,Fin.addCases_right,LinearMap.zero_apply]

/-- A fixed sketch must be injective on the entire positive half.
In any nonzero kernel vector the last nonzero level exposes its own margin. -/
theorem width_lower (A : Counter (m+m) k) (ok : Online (alarm m) A) : m ≤ k := by
  have inj : Function.Injective (A.comp (positives m)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra ne
    obtain ⟨l,hl⟩ := Function.ne_iff.mp ne
    let S := Finset.univ.filter fun j => positives m v j ≠ 0
    have mem (j) : j ∈ S ↔ positives m v j ≠ 0 := by simp [S]
    have h : S.Nonempty := ⟨up l,(mem _).mpr (by rwa [pos_up])⟩
    obtain ⟨i,b,j,hj,rfl⟩ := peak h
    have onS : On S (positives m v) := fun t ht => by
      by_contra e
      exact ht ((mem t).mpr e)
    have eq := hidden_margin b ((online_iff _ _).mp ok S _ onS hv)
    rw [margin_val,pos_up,pos_down,sub_zero] at eq
    apply (mem j).mp hj
    suffices ∀ t, v (level t) = 0 → positives m v t = 0 from this j eq
    intro t
    induction t using Fin.addCases with
    | left i => change v (level (up i)) = 0 → positives m v (up i) = 0
                rw [level_up,pos_up]
                exact id
    | right i => exact fun _ => pos_down _ _
  simpa [Space,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem width_exact (m : ℕ) : SSM.Growth.LeastRank (compile (alarm m)) m := by
  refine ⟨(width_iff_completion _ _).mp ⟨_,margins_online m⟩,?_⟩
  intro k hk
  obtain ⟨A,hA⟩ := (width_iff_completion _ _).mpr hk
  exact width_lower A hA


theorem singleton_distinguished (i : Fin m) :
    Distinguished (alarm m) {up i} := by
  intro x y hx hy rel
  have b : below {up i} i := by simp [below,level_up]
  have a := test_margin (below_empty b hx) (below_empty b hy) rel
  have c := test_margin (below_empty b hy) (below_empty b hx) (fun z => (rel z).symm)
  have nd : down i ∉ ({up i} : Face (m+m)) := by simp [Ne.symm (disjoint i i)]
  rw [hx _ nd,hy _ nd] at a c
  funext j
  by_cases h : j = up i
  · subst j
    omega
  · have hj : j ∉ ({up i} : Face (m+m)) := by simpa
    rw [hx _ hj,hy _ hj]

theorem small {T : Face (m+m)} (dist : Distinguished (alarm m) T) : T.card ≤ 1 := by
  by_cases h : T.Nonempty
  · obtain ⟨i,b,top⟩ := peak h
    have zero (v : Space (m+m)) (hv : On T v) (eq : margins m v i = 0) : v = 0 := by
      have hh := invisible b top hv eq
      rw [(distinguished_iff _ _).mp dist] at hh
      exact hh
    let e (l : Fin (m+m)) : Space (m+m) := Pi.single l 1
    have onE (l) (hl : l ∈ T) : On T (e l) := by
      intro r hr
      have ne : r ≠ l := by rintro rfl; contradiction
      simp [e,ne]
    let c (l) := margins m (e l) i
    apply Finset.card_le_one.mpr
    intro j hj k hk
    by_contra ne
    have nz : c k ≠ 0 := by
      intro err
      have z := congrFun (zero (e k) (onE k hk) err) k
      simp [e] at z
    have lin := zero (c k • e j - c j • e k)
      (by intro r hr; simp [onE j hj r hr,onE k hk r hr])
      (by simp [c,map_smul,mul_comm])
    have z := congrFun lin j
    apply nz
    simpa [e,ne] using z
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem degree_one (hm : 0 < m) : degree (alarm m) = 1 := by
  obtain ⟨T,dist,e⟩ := attained (alarm m)
  apply le_antisymm
  · rw [← e]
    exact small dist
  · simpa using distinguished_le _ _ (singleton_distinguished ⟨0,hm⟩)

/-- Unbounded separation for a Boolean output, for every positive number of levels. -/
theorem separation (hm : 0 < m) :
    degree (alarm m) = 1 ∧ SSM.Growth.LeastRank (compile (alarm m)) m :=
  ⟨degree_one hm,width_exact m⟩

end
end SSM.Priority
