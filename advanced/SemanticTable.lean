import OnlineCriterion
import Adaptive

/-! A single partial rational matrix for a count query. Padding each face
to n rows keeps one uniform row index type, including when n = 0. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical BigOperators
open SSM.FixedMatrix SSM.StreamingBridge SSM.RationalKernel SSM.Adaptive
variable {n m k : ℕ} {Y : Type}

def readTable (P : Table m n) (x : Counts n) (i : Fin m) :=
  answer P i (fun j => (x j : ℤ))

theorem table_word (P : Table m n) (w : Word n) :
    readTable P (hist w) = profile P w := rfl

theorem table_future (P : Table m n) {x y : Counts n}
    (eq : readTable P x = readTable P y) : Future (readTable P) x y := by
  intro z
  have repr (a b : Counts n) : readTable P (a+b) =
      (realize b).foldl (step P) (readTable P a) := by
    have h := online P (realize a ++ realize b)
    rw [List.foldl_append,online,← table_word,← table_word,hist_append,
      realizes,realizes] at h
    exact h.symm
  rw [repr,repr y z,eq]

/-- Split the quotient map. Redundant rows are harmless and avoid
dependent dimensions for the different faces. -/
theorem projection_exists (H : Submodule ℚ (Space n)) :
    ∃ A : Counter n n, ∀ v, A v = 0 ↔ v ∈ H := by
  obtain ⟨g,hg⟩ := H.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.mkQ_surjective)
  refine ⟨g.comp H.mkQ,fun v => ?_⟩
  conv_rhs => rw [← H.ker_mkQ,LinearMap.mem_ker]
  rw [LinearMap.comp_apply]
  constructor
  · intro h
    have e := LinearMap.congr_fun hg (H.mkQ v)
    simpa only [LinearMap.comp_apply,LinearMap.id_apply,h,map_zero] using e.symm
  · intro h
    rw [h,map_zero]

def rows (n : ℕ) := Fintype.card (Face n × Fin n)
def ix (n : ℕ) : (Face n × Fin n) ≃ Fin (rows n) := Fintype.equivFin _

variable (f : Counts n → Y)

def observe (S : Face n) : Counter n n := (projection_exists (hidden f S)).choose

theorem observe_zero (S : Face n) (v : Space n) :
    observe f S v = 0 ↔ v ∈ hidden f S :=
  (projection_exists (hidden f S)).choose_spec v

def compile : Table (rows n) n := fun i j =>
  let e := (ix n).symm i
  if j ∈ e.1 then some (LinearMap.toMatrix' (observe f e.1) e.2 j) else none

theorem entry (S : Face n) (i j : Fin n) :
    compile f (ix n (S,i)) j =
    if j ∈ S then some (LinearMap.toMatrix' (observe f S) i j) else none := by
  simp [compile]

theorem face_score (S : Face n) (i : Fin n) (x : Counts n) (h : On S x) :
    form (row (compile f) (ix n (S,i))) (vec x) = observe f S (vec x) i := by
  have e : Matrix.toLin' (LinearMap.toMatrix' (observe f S)) = observe f S :=
    LinearEquiv.symm_apply_apply _ _
  conv_rhs => rw [← e,Matrix.toLin'_apply]
  change (∑ j, (compile f (ix n (S,i)) j).getD 0 * (x j:ℚ)) =
    ∑ j, LinearMap.toMatrix' (observe f S) i j * (x j:ℚ)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · simp [entry,hj]
  · simp [entry,hj,h j hj]

theorem read_face (S : Face n) (i : Fin n) (x : Counts n) :
    readTable (compile f) x (ix n (S,i)) =
      if On S x then some (observe f S (vec x) i) else none := by
  have ok : feasible (compile f) (ix n (S,i)) (fun j => (x j : ℤ)) ↔ On S x := by
    unfold feasible On
    simp only [entry,Int.natCast_ne_zero]
    constructor
    · intro h j hj
      by_contra ne
      simpa [hj] using h j ne
    · intro h j ne
      have hj : j ∈ S := by by_contra hn; exact ne (h j hn)
      simp [hj]
  have ex : asRat n (fun j => (x j : ℤ)) = vec x := by ext; simp [asRat,vec]
  simp only [readTable,answer,ok,ex]
  split
  · exact congrArg some (face_score f _ _ _ (by assumption))
  · rfl

theorem table_detects {S : Face n} {x y : Counts n} (hx : On S x) (hy : On S y)
    (eq : readTable (compile f) x = readTable (compile f) y) :
    vec x - vec y ∈ hidden f S := by
  rw [← observe_zero,map_sub,sub_eq_zero]
  funext i
  have h := congrFun eq (ix n (S,i))
  simpa only [read_face,if_pos hx,if_pos hy,Option.some.injEq] using h

def supp (x : Counts n) : Face n := Finset.univ.filter fun i => x i ≠ 0

theorem on_iff {x : Counts n} {S : Face n} : On S x ↔ supp x ⊆ S := by
  constructor
  · intro h i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (h i hn)
  · intro h i hi
    by_contra ne
    exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))

theorem table_equal {x y : Counts n} (same : supp x = supp y)
    (hv : vec x - vec y ∈ hidden f (supp x)) :
    readTable (compile f) x = readTable (compile f) y := by
  funext l
  obtain ⟨⟨S,i⟩,rfl⟩ := (ix n).surjective l
  rw [read_face,read_face]
  have h : On S x ↔ On S y := by rw [on_iff,on_iff,same]
  by_cases hx : On S x
  · have g := hidden_mono f (on_iff.mp hx) hv
    rw [← observe_zero,map_sub,sub_eq_zero] at g
    rw [if_pos hx,if_pos (h.mp hx),g]
  · rw [if_neg hx,if_neg (h.not.mp hx)]

theorem pad_support {x : Counts n} {S : Face n} (hx : On S x) :
    supp (x + (fun i => if i ∈ S then 1 else 0)) = S := by
  ext i
  by_cases h : i ∈ S
  · simp [supp,h]
  · simp [supp,h,hx i h]

/-- Preserve the whole rational family. The two queries need not have the
same raw output, or the same equivalence on short histories. -/
theorem compile_hidden (S : Face n) :
    hidden (readTable (compile f)) S = hidden f S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hx,hy,h,rfl⟩
    exact table_detects f hx hy (by simpa using h 0)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hx,hy,h,rfl⟩
    let t : Counts n := fun i => if i ∈ S then 1 else 0
    have ex : supp (x+t) = S := pad_support hx
    have ey : supp (y+t) = S := pad_support hy
    have delta : vec (x+t) - vec (y+t) = vec x - vec y := by
      rw [vec_add,vec_add,add_sub_add_right_eq_sub]
    have mem : vec (x+t) - vec (y+t) ∈ hidden f (supp (x+t)) := by
      rw [ex,delta]
      exact Submodule.subset_span ⟨x,y,hx,hy,h,rfl⟩
    exact Submodule.subset_span ⟨x+t,y+t,on_iff.mpr ex.le,on_iff.mpr ey.le,
      table_future _ (table_equal f (ex.trans ey.symm) mem),delta.symm⟩

theorem preserves_every_map (A : Counter n k) :
    Online f A ↔ Online (readTable (compile f)) A := by
  simp only [online_iff,Admissible,compile_hidden]

theorem matrix_totals (A : Counter n k) (w : Word n) :
    (fun i => form (LinearMap.toMatrix' A i) (asRat n (counts w))) = A (vec (hist w)) := by
  have e : asRat n (counts w) = vec (hist w) := by ext; simp [asRat,counts,vec,hist]
  rw [e]
  have ident : Matrix.toLin' (LinearMap.toMatrix' A) = A := LinearEquiv.symm_apply_apply _ _
  conv_rhs => rw [← ident,Matrix.toLin'_apply]
  rfl

theorem table_width (P : Table m n) :
    (∃ A : Counter n k, Online (readTable P) A) ↔ CompletionRankLE P k := by
  constructor
  · rintro ⟨A,C,fin,c,u,read,ok⟩
    letI : Fintype C := fin
    let e := Fintype.equivFin C
    refine fixed_valid_completion P k
      (words_to_counts P k (LinearMap.toMatrix' A) (Fintype.card C)
      (fun w => e (run A c u w).2) (fun v l => read (v,e.symm l)) ?_)
    intro w i
    simp only [matrix_totals,← run_total A c u w,Equiv.symm_apply_apply]
    exact congrFun (ok w) i
  · intro h
    obtain ⟨M,c,init,u,read,ok⟩ := (streaming_summary_iff_completion P k).mpr h
    let A : Counter n k := Matrix.toLin' M
    let update (_ : Space k) := u
    refine ⟨A,Fin c,inferInstance,init,update,fun z => read z.1 z.2,?_⟩
    intro w
    have eq : (run A init update w).2 = w.foldl u init := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w i ih =>
        simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick,update] at *
        rw [ih]
    have first : (run A init update w).1 =
        fun i => form (M i) (asRat n (counts w)) := by
      rw [run_total,← matrix_totals]
      simp only [A,LinearMap.toMatrix'_toLin']
    funext i
    simpa only [first,eq,table_word,profile] using ok w i

/-- Fixed width for arbitrary total count queries reduces to the same
rational completion problem as the original word-stream theorem. -/
theorem width_iff_completion (k : ℕ) :
    (∃ A : Counter n k, Online f A) ↔ CompletionRankLE (compile f) k := by
  rw [← table_width]
  exact exists_congr (fun A => preserves_every_map f A)

end
end SSM.Semantic
#print axioms SSM.Semantic.compile_hidden
#print axioms SSM.Semantic.preserves_every_map
#print axioms SSM.Semantic.width_iff_completion
