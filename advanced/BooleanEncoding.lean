import FaceTests

/-! One private marker for each row with a nonzero entry. The index
and pivot choices follow input order. Zero-only rows cost no marker. -/
namespace SSM.BooleanTable
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests

variable {m n k : ℕ} (P : Table m n)

def nonzeros (i : Fin m) : Face n :=
  Finset.univ.filter fun j => row P i j ≠ 0

def live : Face m := Finset.univ.filter fun i => (nonzeros P i).Nonempty
abbrev Tag := Fin (live P).card
def size := n + (live P).card

def index (t : Tag P) : Fin m := ((live P).orderIsoOfFin rfl t).val

theorem index_live (t : Tag P) : (nonzeros P (index P t)).Nonempty :=
  (Finset.mem_filter.mp ((live P).orderIsoOfFin rfl t).property).2

theorem index_inj : Function.Injective (index P) := by
  intro t u e
  exact ((live P).orderIsoOfFin rfl).injective (Subtype.ext e)

theorem covers {i : Fin m} {j : Fin n} (nz : row P i j ≠ 0) :
    ∃ t : Tag P, index P t = i := by
  have hi : i ∈ live P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  obtain ⟨t,ht⟩ := ((live P).orderIsoOfFin rfl).surjective ⟨i,hi⟩
  exact ⟨t,congrArg Subtype.val ht⟩

def pivot (t : Tag P) : Fin n := (nonzeros P (index P t)).min' (index_live P t)

theorem pivot_ne (t : Tag P) : row P (index P t) (pivot P t) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (index_live P t))).2

theorem pivot_valid (t : Tag P) : pivot P t ∈ domain P (index P t) := by
  rw [in_domain]
  by_contra h
  apply pivot_ne P t
  cases e : P (index P t) (pivot P t) <;> simp [row,e] at *

def old (j : Fin n) : Fin (size P) := Fin.castAdd (live P).card j
def mark (t : Tag P) : Fin (size P) := Fin.natAdd n t

theorem old_inj : Function.Injective (old P) := Fin.castAdd_injective _ _

theorem mark_inj : Function.Injective (mark P) :=
  fun _ _ h => (Fin.natAdd_inj n).mp h

theorem apart (j : Fin n) (t : Tag P) : old P j ≠ mark P t := by
  intro h
  have e : j.val = n + t.val := congrArg Fin.val h
  omega

theorem split_letters (a : Fin (size P)) :
    (∃ j, old P j = a) ∨ (∃ t, mark P t = a) := by
  change Fin (n + (live P).card) at a
  induction a using Fin.addCases with
  | left j => exact Or.inl ⟨j,rfl⟩
  | right t => exact Or.inr ⟨t,rfl⟩

def base (S : Face n) : Face (size P) := S.image (old P)
def maskSet (t : Tag P) := insert (mark P t) (base P (domain P (index P t)))

theorem old_mem (j : Fin n) (S : Face n) : old P j ∈ base P S ↔ j ∈ S :=
  by simp only [base,Finset.mem_image,(old_inj P).eq_iff,exists_eq_right]

theorem mark_out (t : Tag P) (S : Face n) : mark P t ∉ base P S := by
  intro h
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
  exact apart P j t e

theorem old_mask (j : Fin n) (t : Tag P) :
    old P j ∈ maskSet P t ↔ j ∈ domain P (index P t) := by
  simp only [maskSet,Finset.mem_insert,apart,old_mem,false_or]

theorem mark_mask (u t : Tag P) :
    mark P u ∈ maskSet P t ↔ u = t := by
  simp only [maskSet,Finset.mem_insert,mark_out,or_false,(mark_inj P).eq_iff]

theorem base_mask (S : Face n) (t : Tag P) :
    base P S ⊆ maskSet P t ↔ S ⊆ domain P (index P t) := by
  constructor
  · exact fun h j hj => (old_mask P j t).mp (h ((old_mem P j S).mpr hj))
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact (old_mask P _ t).mpr (h hj)

/-- Embed ordinary vectors by padding the marker coordinates with zeros. -/
def embed : Counter n (size P) :=
  LinearMap.pi fun i => Fin.addCases (motive:=fun _ => Space n →ₗ[ℚ] ℚ)
    (fun j => LinearMap.proj j) (fun _ => 0) i

theorem embed_old (x : Space n) (j : Fin n) : embed P x (old P j) = x j := by
  simp only [embed,old,LinearMap.pi_apply,Fin.addCases_left,LinearMap.proj_apply]

theorem embed_mark (x : Space n) (t : Tag P) : embed P x (mark P t) = 0 := by
  simp only [embed,mark,LinearMap.pi_apply,Fin.addCases_right,LinearMap.zero_apply]

theorem embed_on {v : Space n} {S : Face n} (onS : On S v) :
    On (base P S) (embed P v) := by
  intro a ha
  rcases split_letters P a with ⟨j,rfl⟩|⟨t,rfl⟩
  · exact (embed_old P v j).trans (onS j (mt (old_mem P j S).mpr ha))
  · exact embed_mark P v t

def project : Counter (size P) n := LinearMap.pi fun j => LinearMap.proj (old P j)

/-- Subtract the multiplicity of every marker from its pivot.
A marker column of the lifted map is the negative of that pivot column. -/
def collapse : Counter (size P) n :=
  project P - ∑ t : Tag P, (LinearMap.proj (mark P t) : Space (size P) →ₗ[ℚ] ℚ).smulRight
    (Pi.single (pivot P t) (1:ℚ))

theorem collapse_apply (x : Space (size P)) :
    collapse P x = project P x -
      ∑ t : Tag P, x (mark P t) • (Pi.single (pivot P t) 1 : Space n) := by
  simp only [collapse,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply]

theorem ordinary {x : Space (size P)} (h : ∀ t, x (mark P t) = 0) :
    collapse P x = project P x := by simp [collapse_apply,h]

theorem collapse_embed (v : Space n) : collapse P (embed P v) = v := by
  rw [ordinary P (embed_mark P v)]
  exact funext (embed_old P v)

theorem embed_collapse {x : Space (size P)} {S : Face n} (onS : On (base P S) x) :
    embed P (collapse P x) = x ∧ On S (collapse P x) := by
  have zero (t) := onS (mark P t) (mark_out P t S)
  rw [ordinary P zero]
  constructor
  · funext a
    rcases split_letters P a with ⟨j,rfl⟩|⟨t,rfl⟩
    · exact embed_old P _ j
    · exact (embed_mark P _ _).trans (zero t).symm
  · intro j hj
    exact onS (old P j) (mt (old_mem P j S).mp hj)

theorem single_tag {x : Space (size P)} {t : Tag P} (h : On (maskSet P t) x) :
    collapse P x = project P x - x (mark P t) • (Pi.single (pivot P t) 1 : Space n) := by
  rw [collapse_apply,Finset.sum_eq_single t]
  · intro s _ ne
    rw [h _ (mt (mark_mask P s t).mp ne),zero_smul]
  · simp

theorem collapse_on {x : Space (size P)} {t : Tag P} (h : On (maskSet P t) x) :
    On (domain P (index P t)) (collapse P x) := by
  intro j hj
  have off : j ≠ pivot P t := fun e => hj (e ▸ pivot_valid P t)
  rw [single_tag P h,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne off,smul_zero,sub_zero]
  exact h _ (mt (old_mask P j t).mp hj)

def raiseMap (A : Counter n k) : Counter (size P) k := A.comp (collapse P)
def restrictMap (B : Counter (size P) k) : Counter n k := B.comp (embed P)

theorem retract (A : Counter n k) : restrictMap P (raiseMap P A) = A := by
  apply LinearMap.ext
  intro v
  simp only [restrictMap,raiseMap,LinearMap.comp_apply,collapse_embed]

def value (t : Tag P) : Test (size P) := (score P (index P t)).comp (collapse P)

def bit (x : Counts (size P)) : Bool :=
  decide (∃ t : Tag P, (∀ j, j ∉ maskSet P t → x j = 0) ∧
    x (mark P t) ≠ 0 ∧ 0 < value P t (vec x))

theorem bit_iff (x : Counts (size P)) :
    bit P x = true ↔ ∃ t, On (maskSet P t) x ∧ x (mark P t) ≠ 0 ∧
      0 < value P t (vec x) := by
  rw [bit,decide_eq_true_eq]
  rfl

theorem unit_on {a : Fin n} {S : Face n} (ha : a ∈ S) {R : Type} [Zero R] (r : R) :
    On S (Pi.single a r : Fin n → R) := by
  intro b hb
  exact Pi.single_eq_of_ne (fun e : b = a => hb (e ▸ ha)) _

theorem collapse_old (j : Fin n) :
    collapse P (Pi.single (old P j) 1) = Pi.single j 1 := by
  rw [ordinary P (fun t => Pi.single_eq_of_ne (Ne.symm (apart P j t)) _)]
  funext i
  change (Pi.single (old P j) (1:ℚ) : Space (size P)) (old P i) = _
  simp [Pi.single_apply,(old_inj P).eq_iff]

theorem collapse_mark (t : Tag P) :
    collapse P (Pi.single (mark P t) 1) = -(Pi.single (pivot P t) 1 : Space n) := by
  have e : project P (Pi.single (mark P t) 1) = 0 :=
    funext fun j => Pi.single_eq_of_ne (apart P j t) _
  rw [single_tag P (unit_on ((mark_mask P t t).mpr rfl) (1:ℚ)),e,
    Pi.single_eq_same,one_smul,zero_sub]

theorem value_old (t : Tag P) (j : Fin n) :
    value P t (Pi.single (old P j) 1) = row P (index P t) j := by
  rw [value,LinearMap.comp_apply,collapse_old,score,form_basis]

theorem value_mark (t : Tag P) :
    value P t (Pi.single (mark P t) 1) = -row P (index P t) (pivot P t) := by
  rw [value,LinearMap.comp_apply,collapse_mark,map_neg,score,form_basis]

theorem same_range (A : Counter n k) :
    LinearMap.range (raiseMap P A) = LinearMap.range A :=
  LinearMap.range_comp_of_range_eq_top A (LinearMap.range_eq_top.mpr
    (fun v => ⟨embed P v,collapse_embed P v⟩))

end SSM.BooleanTable
#print axioms SSM.BooleanTable.retract
#print axioms SSM.BooleanTable.same_range
