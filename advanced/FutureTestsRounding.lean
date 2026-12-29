import FutureTestsOscillation

/-! Deterministic phase-aware labels. Initial states may be prescribed.
The only density condition is on the histories actually reached. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
variable {P d m : ℕ}

def Net {X Y : Type} [PseudoMetricSpace Y] (f : X → Y) (r : ℝ) (m : ℕ) : Prop :=
  ∃ rep : Fin m → X, ∀ x, ∃ i, dist (f x) (f (rep i)) ≤ r

namespace Model
variable (M : Model P d) {p q r : Fin P}

/-- No auxiliary input to readout. One label set is reused at every phase. -/
structure Code (m : ℕ) where
  init : ∀ p, M.Point p → Fin m
  update : ∀ {p q}, M.Edge p q → Fin m → Fin m
  read : ∀ p, M.Menu p → Fin m → ℝ

abbrev Start := ∀ p, Set (M.Point p)

variable {M} (A : M.Start)

def reachable (q : Fin P) : Set (M.Point q) :=
  {y | ∃ p, ∃ x ∈ A p, ∃ v : M.Path p q, v.run x = y}

def DenseStart := ∀ q, Dense (reachable A q)

theorem any_start (M : Model P d) : DenseStart (M:=M) (fun _ => Set.univ) := by
  intro q y
  exact subset_closure ⟨q,y,Set.mem_univ _,.nil q,rfl⟩

namespace Code
variable (C : M.Code m)

def follow : {p q : Fin P} → M.Path p q → Fin m → Fin m
  | _,_,.nil _,l => l
  | _,_,.cons e u,l => follow u (C.update e l)

theorem follow_append (u : M.Path p q) (v : M.Path q r) (l : Fin m) :
    C.follow (u.append v) l = C.follow v (C.follow u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons e u ih => simp only [Path.append,follow,ih]

def output (t : M.Exp p) (l : Fin m) : ℝ := C.read t.dest t.read (C.follow t.path l)

def Correct (ε : ℝ) := ∀ p, ∀ x ∈ A p, ∀ t : M.Exp p,
  |t.answer x - C.output t (C.init p x)| ≤ ε

def occupies (q : Fin P) (l : Fin m) (y : M.Point q) : Prop :=
  ∃ p, ∃ x ∈ A p, ∃ v : M.Path p q, v.run x = y ∧ C.follow v (C.init p x) = l

variable {A} {ε : ℝ}

theorem continuation (ok : C.Correct A ε) {l : Fin m} {x : M.Point p}
    (h : C.occupies A p l x) (t : M.Exp p) : |t.answer x - C.output t l| ≤ ε := by
  obtain ⟨q,y,hy,v,rfl,rfl⟩ := h
  have e := ok q y hy (t.before v)
  rw [Exp.answer_before,output,show (t.before v).path = v.append t.path from rfl,
    follow_append] at e
  exact e

theorem nearby (T : M.Tests p) (he : 0 ≤ ε) (ok : C.Correct A ε)
    {l : Fin m} {x y : M.Point p} (hx : C.occupies A p l x) (hy : C.occupies A p l y) :
    dist (T.sig x) (T.sig y) ≤ 2*ε := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  let a := C.output (T.test i) l
  have dx : dist (T.sig x i) a ≤ ε := by
    rw [Real.dist_eq]; exact C.continuation ok hx _
  have dy : dist (T.sig y i) a ≤ ε := by
    rw [Real.dist_eq]; exact C.continuation ok hy _
  linarith [dist_triangle_right (T.sig x i) (T.sig y i) a]

theorem lower (T : M.Tests p) (hd : DenseStart A) (he : 0 ≤ ε) (ok : C.Correct A ε) :
    Net T.sig (2*ε) m := by
  have pick (l : Fin m) : ∃ y, (∃ x, C.occupies A p l x) → C.occupies A p l y := by
    by_cases h : ∃ x, C.occupies A p l x
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun e => False.elim (h e)⟩
  choose rep good using pick
  let balls := ⋃ l, {x : M.Point p | dist (T.sig x) (T.sig (rep l)) ≤ 2*ε}
  have closed : IsClosed balls := isClosed_iUnion_of_finite fun l =>
    isClosed_le (T.sig_cont.dist continuous_const) continuous_const
  have sub : reachable A p ⊆ balls := by
    rintro _ ⟨q,x,hx,v,rfl⟩
    let l := C.follow v (C.init q x)
    have h : C.occupies A p l (v.run x) := ⟨q,x,hx,v,rfl,rfl⟩
    exact Set.mem_iUnion.mpr ⟨l,C.nearby T he ok h (good l ⟨_,h⟩)⟩
  refine ⟨rep,fun x => ?_⟩
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (closure_minimal sub closed (hd p x))
  exact ⟨l,hl⟩

end Code

def rounded (rep : ∀ p, Fin m → M.Point p) (enc : ∀ p, M.Point p → Fin m) :
    M.Code m where
  init := enc
  update := fun {p q} e l => enc q (M.step e (rep p l))
  read := fun p j l => (M.now p j).answer (rep p l)

variable {A} (T : M.Family) {K θ δ ε : ℝ}

/-- The current rounding is compared with the exact remaining suffix.
There is one rounding at initialization and one after each public step. -/
theorem chronological (rep : ∀ p, Fin m → M.Point p)
    (enc : ∀ p, M.Point p → Fin m)
    (close : ∀ p x, D T p x (rep p (enc p x)) ≤ δ)
    (hk : 0 < K) (ht : 0 < θ)
    (decay : ∀ p (t : M.Exp p) (x y : M.Point p),
      |t.answer x - t.answer y| ≤ K * θ^t.path.len * D T p x y)
    (v : M.Path p q) (i : M.Menu q) (x : M.Point p) :
    |(Exp.mk q v i).answer x - (rounded rep enc).output ⟨q,v,i⟩ (enc p x)| ≤
      K * δ * ∑ j ∈ Finset.range (v.len+1), θ^j := by
  have h (p) (t : M.Exp p) (x : M.Point p) :
      |t.answer x - t.answer (rep p (enc p x))| ≤ K * δ * θ^t.path.len :=
    (decay _ _ _ _).trans
      ((mul_le_mul_of_nonneg_left (close p x) (by positivity : 0 ≤ K * θ^t.path.len)).trans_eq
        (by ring))
  induction v with
  | nil p =>
    have b := h p ⟨p,.nil p,i⟩ x
    simp only [Path.len,Nat.zero_add,pow_zero,mul_one,Finset.sum_range_one] at b ⊢
    exact b
  | @cons p q r e v ih =>
    let t : M.Exp p := ⟨r,.cons e v,i⟩
    let y := rep p (enc p x)
    let z := (rounded rep enc).output t (enc p x)
    have a := h p t x
    have b : |t.answer y - z| ≤ K * δ * ∑ j ∈ Finset.range (v.len+1), θ^j :=
      by simpa only [z,t,Exp.answer_run,Path.run,Code.output,Code.follow,rounded,y]
        using ih i (M.step e y)
    apply le_trans (abs_sub_le (t.answer x) (t.answer y) z)
    have cmp : |t.answer x - t.answer y| ≤ K * δ * θ^(v.len+1) := a
    rw [Path.len,Finset.sum_range_succ,mul_add,add_comm]
    exact add_le_add b cmp

/-- The radius multiplier is fixed before the tolerance, number of labels
or prescribed initial conditions are chosen. -/
theorem round_all (hf : M.Forgets) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ m,
      (∀ p, Net (T p).sig (c*ε) m) →
      ∃ C : M.Code m, ∀ A : M.Start, C.Correct A ε := by
  obtain ⟨K,θ,hk,ht,hlt,decay⟩ := exponential T hf
  have diff : 0 < 1-θ := by linarith
  let c := (1-θ)/K
  refine ⟨c,div_pos diff hk,?_⟩
  intro ε he m h
  unfold Net at h
  choose rep good using h
  choose enc round using good
  refine ⟨rounded rep enc,?_⟩
  rintro A p x _ ⟨q,v,i⟩
  apply (chronological T rep enc round hk ht decay v i x).trans
  calc
    _ = ε * ((∑ j ∈ Finset.range (v.len+1), θ^j) * (1-θ)) := by
      unfold c
      field_simp
      ring
    _ = ε * (1-θ^(v.len+1)) := by rw [geom_sum_mul_neg]
    _ ≤ ε := mul_le_of_le_one_right he.le (sub_le_self _ (by positivity))

end Model
end
end SSM.FutureTests
#print axioms SSM.FutureTests.Model.Code.lower
#print axioms SSM.FutureTests.Model.chronological
#print axioms SSM.FutureTests.Model.round_all