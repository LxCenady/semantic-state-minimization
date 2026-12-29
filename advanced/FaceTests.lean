import Distinguished
import Modulus

/-! A query need only expose a linear test through continuations.
It need not return the score itself. This interface applies to both
partial tables and Boolean observations. -/
namespace SSM.FaceTests
noncomputable section
open scoped Classical
open SSM.Semantic SSM.FixedMatrix SSM.Adaptive
variable {m n : ℕ} {Y : Type}

abbrev Test (n : ℕ) := Space n →ₗ[ℚ] ℚ

def Describes (f : Counts n → Y) (D : Fin m → Face n) (L : Fin m → Test n) :=
  ∀ S : Face n, ∀ v : Space n, On S v →
    (v ∈ hidden f S ↔ ∀ i, S ⊆ D i → L i v = 0)

theorem on_add (x z : Counts n) (S : Face n) :
    On S (x+z) ↔ On S x ∧ On S z := by
  simp only [On,Pi.add_apply,Nat.add_eq_zero_iff,forall_and]

theorem on_grow {R : Type} [Zero R] {x : Fin n → R} {S T : Face n}
    (sub : S ⊆ T) (h : On S x) : On T x :=
  fun i hi => h i (fun a => hi (sub a))

/-- Common padding aligns supports. All future suffixes then activate
the same domains on the two sides and preserve active score equality. -/
theorem by_tests (f : Counts n → Y) (D : Fin m → Face n) (L : Fin m → Test n)
    (detect : ∀ i x y, On (D i) x → On (D i) y → Future f x y →
      L i (vec x) = L i (vec y))
    (read : ∀ x y, supp x = supp y →
      (∀ i, On (D i) x → L i (vec x) = L i (vec y)) → f x = f y) :
    Describes f D L := by
  intro S v hv
  constructor
  · intro mem i sub
    clear hv
    induction mem using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨x,y,hx,hy,eq,rfl⟩ := hd
      rw [map_sub,detect i x y (on_grow sub hx) (on_grow sub hy) eq,sub_self]
    | zero => exact map_zero _
    | add _ _ _ _ h g => simp only [map_add,h,g,add_zero]
    | smul _ _ _ h => simp only [map_smul,h,smul_zero]
  · intro zero
    obtain ⟨b,x,y,hb,hx,hy,e⟩ := rational_difference S v hv
    apply ((hidden f S).smul_mem_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
    let t : Counts n := fun i => if i ∈ S then 1 else 0
    have ex : supp (x+t) = S := pad_support hx
    have ey : supp (y+t) = S := pad_support hy
    have delta : vec (x+t) - vec (y+t) = (b:ℚ) • v := by
      rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]
    apply Submodule.subset_span
    refine ⟨x+t,y+t,on_iff.mpr ex.le,on_iff.mpr ey.le,?_,delta.symm⟩
    intro z
    apply read
    · ext i
      have a : x i + t i ≠ 0 ↔ y i + t i ≠ 0 := by
        have g : i ∈ supp (x+t) ↔ i ∈ supp (y+t) := by rw [ex,ey]
        simpa [supp] using g
      simp only [supp,Finset.mem_filter,Pi.add_apply,Finset.mem_univ,true_and]
      omega
    · intro i hi
      have sub := on_iff.mp ((on_add _ _ _).mp hi).1
      rw [ex] at sub
      rw [← sub_eq_zero,← map_sub,vec_add (x+t) z,vec_add (y+t) z,
        add_sub_add_right_eq_sub,
        delta,map_smul,zero i sub,smul_zero]

theorem distinguished {f : Counts n → Y} {D : Fin m → Face n} {L : Fin m → Test n}
    (spec : Describes f D L) (S : Face n) :
    Distinguished f S ↔ ∀ v : Space n, On S v → (∀ i, S ⊆ D i → L i v = 0) → v = 0 := by
  rw [distinguished_iff]
  constructor
  · intro trivialKer v hv e
    have mem := (spec S v hv).mpr e
    rwa [trivialKer,Submodule.mem_bot] at mem
  · intro inj
    apply bot_unique
    intro v mem
    have hv := hidden_on f mem
    exact inj v hv ((spec S v hv).mp mem)

variable (P : Table m n)

def domain (i : Fin m) : Face n := Finset.univ.filter fun j => (P i j).isSome

theorem in_domain (i : Fin m) (j : Fin n) :
    j ∈ domain P i ↔ (P i j).isSome := by simp [domain]

def score (i : Fin m) : Test n := form (row P i)

theorem table_value (i : Fin m) (x : Counts n) :
    readTable P x i = if On (domain P i) x then some (score P i (vec x)) else none := by
  have feas : feasible P i (fun j => (x j : ℤ)) ↔ On (domain P i) x := by
    simp only [feasible,Int.natCast_ne_zero,On,in_domain]
    exact forall_congr' fun _ => not_imp_comm.symm
  have cast : SSM.RationalKernel.asRat n (fun j => (x j : ℤ)) = vec x := by
    ext; simp [SSM.RationalKernel.asRat,vec]
  simp only [readTable,answer,feas,cast,score]

theorem table_spec : Describes (readTable P) (domain P) (score P) := by
  apply by_tests
  · intro i x y hx hy h
    have e : readTable P x = readTable P y := by simpa using h 0
    simpa only [table_value,if_pos hx,if_pos hy,Option.some.injEq] using congrFun e i
  · intro x y same eq
    funext i
    have ok : On (domain P i) x ↔ On (domain P i) y := by rw [on_iff,on_iff,same]
    rw [table_value,table_value]
    by_cases h : On (domain P i) x
    · rw [if_pos h,if_pos (ok.mp h),eq i h]
    · rw [if_neg h,if_neg (mt ok.mpr h)]

theorem projected (S : Face n) (v : Space n) :
    (block P S).mulVecLin v = 0 ↔
      ∀ i, S ⊆ domain P i → score P i (fun j => if j ∈ S then v j else 0) = 0 := by
  have eq (i : Fin m) : (block P S).mulVecLin v i =
      if S ⊆ domain P i then score P i (fun j => if j ∈ S then v j else 0) else 0 := by
    have act : i ∈ active P S ↔ S ⊆ domain P i := by
      simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.subset_iff,in_domain]
    change (∑ j, block P S i j * v j) = _
    by_cases sub : S ⊆ domain P i
    · rw [if_pos sub]
      change _ = ∑ j, row P i j * (if j ∈ S then v j else 0)
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [block,act,sub,hj]
    · simp [block,act,sub]
  constructor
  · intro h i hi
    simpa only [eq,if_pos hi,Pi.zero_apply] using congrFun h i
  · intro h
    funext i
    rw [eq]
    split
    · exact h i (by assumption)
    · rfl

theorem block_eq_hidden (S : Face n) (v : Space n) :
    (block P S).mulVecLin v = 0 ↔
      (fun j => if j ∈ S then v j else 0) ∈ hidden (readTable P) S :=
  (projected P S v).trans ((table_spec P) S _ (by intro j hj; simp [hj])).symm

/-- Converting a table to its query and compiling it back preserves
the rank on *each* support, even when the table gains redundant rows. -/
theorem block_rank (S : Face n) :
    (block (compile (readTable P)) S).rank = (block P S).rank := by
  let A := (block (compile (readTable P)) S).mulVecLin
  let B := (block P S).mulVecLin
  have ker : LinearMap.ker A = LinearMap.ker B := by
    apply Submodule.ext
    intro v
    simp only [A,B,LinearMap.mem_ker,block_eq_hidden,compile_hidden]
  have a := A.finrank_range_add_finrank_ker
  rw [ker] at a
  exact Nat.add_right_cancel (a.trans B.finrank_range_add_finrank_ker.symm)

theorem table_degree : degree (readTable P) = q P := by
  simp only [degree,q,block_rank]

end
end SSM.FaceTests
#print axioms SSM.FaceTests.by_tests
#print axioms SSM.FaceTests.table_degree
