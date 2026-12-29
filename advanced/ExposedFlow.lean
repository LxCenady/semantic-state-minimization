import ExposedLoops

/-! A nonnegative integral circulation is a sum of closed walks based
at possibly different vertices. Repeating each walk N times inside fixed
access and return paths realizes N times its score plus fixed overhead. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset SSM.CycleDefect
variable {Q A J : Type} (d : System Q A J)

def mark (p q : Q) : ℤ := if p = q then 1 else 0
def incidence (q : Q) (e : Q × A) := mark e.1 q - mark (d.step e.1 e.2) q

variable [Fintype Q] [Fintype A]

def balance (x : Q × A → ℤ) (q : Q) := ∑ e, d.incidence q e * x e
def eval (x : Q × A → ℤ) (i : J) := ∑ e, d.weight e.1 e.2 i * x e

def reduce (x : Q × A → ℤ) (e u : Q × A) := x u - if u = e then 1 else 0

theorem remove_eq (x f : Q × A → ℤ) (e : Q × A) :
    ∑ u, f u * reduce x e u = (∑ u, f u * x u) - f e := by
  simp [reduce,mul_sub,sum_sub_distrib,mul_ite]

theorem remove_props {x : Q × A → ℤ} (nn : ∀ e, 0 ≤ x e)
    {p : Q} {a : A} (h : 0 < x (p,a)) :
    (∀ e, 0 ≤ reduce x (p,a) e) ∧
    ((∑ e, reduce x (p,a) e):ℤ).toNat < (∑ e, x e).toNat ∧
    (∀ i, d.eval x i = d.weight p a i + d.eval (reduce x (p,a)) i) ∧
    ∀ j, d.balance (reduce x (p,a)) j = d.balance x j - d.incidence j (p,a) := by
  have non (e) : 0 ≤ reduce x (p,a) e := by
    by_cases eq : e = (p,a)
    · simp [reduce,eq]; omega
    · simpa [reduce,eq] using nn e
  refine ⟨non,?_,?_,fun _ => remove_eq _ _ _⟩
  · have sum : 0 ≤ ∑ e, reduce x (p,a) e := sum_nonneg fun i _ => non i
    have e := remove_eq x (fun _ => 1) (p,a)
    simp only [one_mul] at e
    omega
  · intro i
    unfold eval
    rw [remove_eq]
    ring

theorem outgoing {x : Q × A → ℤ} (nn : ∀ e, 0 ≤ x e) (p : Q)
    (pos : 0 < d.balance x p) : ∃ a, 0 < x (p,a) := by
  apply Classical.byContradiction
  intro no
  apply not_le_of_gt pos
  refine sum_nonpos ?_
  intro e _
  by_cases eq : e.1 = p
  · obtain ⟨q,a⟩ := e
    change q = p at eq
    subst q
    have zero : x (p,a) = 0 := le_antisymm (le_of_not_gt (fun h => no ⟨a,h⟩)) (nn _)
    simp [zero]
  · have h : d.incidence p e ≤ 0 := by simp [incidence,mark,eq]; split <;> simp
    exact mul_nonpos_of_nonpos_of_nonneg h (nn _)

/-- Follow positive residual counts from the vertex with surplus to the
vertex with deficit, leaving a balanced remainder. -/
theorem walk (x : Q × A → ℤ) (nn : ∀ e, 0 ≤ x e) (p q : Q)
    (eq : ∀ i, d.balance x i = mark p i - mark q i) :
    ∃ (v : List A) (y : Q × A → ℤ), run d.step p v = q ∧
      (∀ e, 0 ≤ y e) ∧ (∀ j, d.balance y j = 0) ∧
      (∑ e, y e).toNat ≤ (∑ e, x e).toNat ∧
      ∀ i, d.eval x i = d.total p v i + d.eval y i := by
  by_cases h : p = q
  · subst q
    exact ⟨[],x,rfl,nn,by simpa using eq,le_rfl,fun i => (zero_add _).symm⟩
  obtain ⟨a,ha⟩ := d.outgoing nn p (by simp [eq,mark,Ne.symm h])
  obtain ⟨non,lt,reward,flow⟩ := d.remove_props nn ha
  have next (i) : d.balance (reduce x (p,a)) i = mark (d.step p a) i - mark q i := by
    rw [flow,eq,incidence]
    ring
  obtain ⟨w,y,runw,hy,bal,cap,cost⟩ := walk _ non _ _ next
  refine ⟨a::w,y,runw,hy,bal,cap.trans lt.le,fun i => ?_⟩
  rw [reward,cost]
  exact (add_assoc _ _ _).symm
termination_by (∑ e, x e).toNat

omit [Fintype Q] [Fintype A] in
theorem repeat_loop (p : Q) (v : List A) (cl : run d.step p v = p) (n : ℕ) :
    ∃ u : List A, run d.step p u = p ∧ ∀ i, d.total p u i = n*d.total p v i := by
  induction n with
  | zero => exact ⟨[],rfl,fun _ => by simp [total,score]⟩
  | succ n ih =>
    obtain ⟨w,h,e⟩ := ih
    refine ⟨v++w,by rw [run_append,cl,h],fun i => ?_⟩
    rw [total_append,cl,e]
    push_cast
    ring

theorem realize_flow (x : Q × A → ℤ) (nn : ∀ e, 0 ≤ x e)
    (flow : ∀ i, d.balance x i = 0) :
    ∃ b : J → ℤ, ∀ n : ℕ, ∃ w : d.Loop, w.Rich ∧
      ∀ i, w.val i = b i + n*d.eval x i := by
  by_cases zero : ∀ e, x e = 0
  · exact ⟨d.universal.val,fun _ => ⟨d.universal,d.rich,fun _ => by simp [eval,zero]⟩⟩
  push_neg at zero
  obtain ⟨⟨p,a⟩,ne⟩ := zero
  have h : 0 < x (p,a) := lt_of_le_of_ne (nn _) ne.symm
  obtain ⟨non,lt,reward,rest⟩ := d.remove_props nn h
  have next (i) : d.balance (reduce x (p,a)) i = mark (d.step p a) i - mark p i := by
    rw [rest,flow,incidence]
    ring
  obtain ⟨v,y,hv,hy,bal,cap,cost⟩ := d.walk _ non _ _ next
  have small := cap.trans_lt lt
  obtain ⟨b,hb⟩ := realize_flow y hy bal
  obtain ⟨u,hu⟩ := d.connected d.o p
  obtain ⟨t,ht⟩ := d.connected p d.o
  refine ⟨fun i => b i+d.total d.o u i+d.total p t i,?_⟩
  intro n
  obtain ⟨w,rich,hw⟩ := hb n
  obtain ⟨s,hs,vals⟩ := d.repeat_loop p (a::v) hv n
  let loop : d.Loop := ⟨u++s++t,by rw [run_append,run_append,hu,hs,ht]⟩
  refine ⟨w.join loop,rich.join loop,fun i => ?_⟩
  have l : loop.val i = d.total d.o u i+d.total p s i+d.total p t i := by
    simp only [Loop.val,loop,total_append,run_append,hu,hs]
  have first : d.total p (a::v) i = d.weight p a i + d.total (d.step p a) v i := rfl
  rw [Loop.join_val,l,hw,vals,first,reward,cost]
  ring
termination_by (∑ e, x e).toNat

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.realize_flow
