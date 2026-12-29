import ExposedEliminate
import ExposedFlow

/-! The circulation equations, with one inequality per rival whose score
must be strictly lower. Both real and integral edge-count models occur. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset Elim
variable {Q A J : Type} (d : System Q A J)

def gain (i j : J) (e : Q × A) := d.weight e.1 e.2 i - d.weight e.1 e.2 j

variable [Fintype Q] [Fintype A]

def Circulation (x : Q × A → ℝ) := (∀ e, 0 ≤ x e) ∧
  ∀ q, ∑ e, (d.incidence q e:ℝ) * x e = 0

def form (x : Q × A → ℝ) (i : J) := ∑ e, (d.weight e.1 e.2 i:ℝ) * x e

def Equivalent (i j : J) := ∀ x, d.Circulation x → d.form x i = d.form x j

def Exposed (i : J) := ∃ x, d.Circulation x ∧ (∀ e, 0 < x e) ∧
  ∀ j, ¬d.Equivalent i j → d.form x j < d.form x i

def unitRow (e : Q × A) : Row (Q × A) := (fun u => if u = e then 1 else 0,0)

def rows (i : J) (L : Finset J) : Finset (Row (Q × A)) :=
  ((univ.image unitRow ∪ univ.image (fun q => (d.incidence q,0))) ∪
    univ.image (fun q => (-d.incidence q,0))) ∪ L.image (fun j => (d.gain i j,1))

theorem real_rows {x : Q × A → ℝ} {i : J} {L : Finset J} (flow : d.Circulation x)
    (wins : ∀ j ∈ L, d.form x j < d.form x i) : ∀ r ∈ d.rows i L, RealOK x r := by
  intro r hr
  simp only [rows,mem_union,mem_image,mem_univ,true_and] at hr
  rcases hr with ((⟨e,rfl⟩|⟨q,rfl⟩)|⟨q,rfl⟩)|⟨j,hj,rfl⟩
  · simp [RealOK,unitRow,ite_mul,flow.1]
  · simp [RealOK,flow.2]
  · simp [RealOK,neg_mul,sum_neg_distrib,flow.2]
  · have h := sub_pos.mpr (wins j hj)
    unfold form at h
    simp only [RealOK,gain,Int.cast_sub,sub_mul,sum_sub_distrib]
    exact ⟨h.le,fun _ => h⟩

theorem int_rows {x : Q × A → ℤ} {i : J} {L : Finset J}
    (h : ∀ r ∈ d.rows i L, (r.2:ℤ) ≤ ∑ e, r.1 e*x e) :
    (∀ e, 0 ≤ x e) ∧ (∀ q, d.balance x q = 0) ∧
    ∀ j ∈ L, d.eval x j < d.eval x i := by
  refine ⟨fun e => ?_,fun q => ?_,fun j hj => ?_⟩
  · have le := h (unitRow e) (by simp [rows])
    simpa [unitRow,ite_mul] using le
  · have a := h (d.incidence q,0) (by simp [rows])
    have b := h (-d.incidence q,0) (by simp [rows])
    simp only [Nat.cast_zero,Pi.neg_apply,neg_mul,sum_neg_distrib] at a b
    unfold balance
    omega
  · have u := h (d.gain i j,1) (by
      exact mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩))
    simp only [gain,sub_mul,sum_sub_distrib,Nat.cast_one] at u
    unfold eval
    omega

/-- Repetition overcomes the fixed connector overhead for all the
finitely many strict inequalities at once. -/
theorem win_loop {x : Q × A → ℤ} {i : J} {L : Finset J}
    (h : ∀ r ∈ d.rows i L, (r.2:ℤ) ≤ ∑ e, r.1 e*x e) :
    ∃ w : d.Loop, w.Rich ∧ ∀ j ∈ L, w.val j < w.val i := by
  obtain ⟨nn,flow,win⟩ := d.int_rows h
  obtain ⟨b,hb⟩ := d.realize_flow x nn flow
  let n := L.sup (fun j => (b j-b i).natAbs) + 1
  obtain ⟨w,rich,eq⟩ := hb n
  refine ⟨w,rich,?_⟩
  intro j hj
  have upper : (b j-b i).natAbs < n :=
    Nat.lt_succ_of_le (le_sup (f:=fun j => (b j-b i).natAbs) hj)
  have dom := mul_le_mul_of_nonneg_left (show d.eval x j+1 ≤ d.eval x i from win _ hj)
    (Int.ofNat_nonneg n)
  rw [eq,eq]
  rw [mul_add,mul_one] at dom
  omega

theorem lift_strict {x : Q × A → ℝ} {i : J} {L : Finset J} (flow : d.Circulation x)
    (wins : ∀ j ∈ L, d.form x j < d.form x i) :
    ∃ w : d.Loop, w.Rich ∧ ∀ j ∈ L, w.val j < w.val i := by
  obtain ⟨_,h⟩ := Elim.realize _ x (d.real_rows flow wins)
  exact d.win_loop h

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.lift_strict
