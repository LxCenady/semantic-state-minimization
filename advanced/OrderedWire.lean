import OrderedConditionalChange

/-! Reference numbering for fixed-length answer words. The two directions
of Exact include range, domain, and both inverse equations. -/
namespace SSM.OrderedWorkload.Wire
open List Runs
variable {A B : Type}

structure Book (B : Type) where
  rows : ℕ
  states : ℕ
  decode : ℕ → List B
  encode : List B → ℕ

structure Exact (b : Book B) (P : List B → Prop) : Prop where
  size : ∀ y, P y → y.length = b.rows
  enc : ∀ y, P y → b.encode y < b.states ∧ b.decode (b.encode y) = y
  dec : ∀ i, i < b.states → P (b.decode i) ∧ b.encode (b.decode i) = i

variable {P T : List B → Prop} {b c : Book B}

theorem Exact.congr (h : Exact b P) (eq : ∀ y, P y ↔ T y) : Exact b T := by
  rwa [← show P = T from funext fun i => propext (eq i)]

def Exact.codec (h : Exact b P) : {y // P y} ≃ Fin b.states where
  toFun y := ⟨_,(h.enc y.val y.property).1⟩
  invFun i := ⟨_,(h.dec i.val i.isLt).1⟩
  left_inv y := Subtype.ext (h.enc y.val y.property).2
  right_inv i := Fin.ext (h.dec i.val i.isLt).2

def recode (b c : Book B) (i : ℕ) := c.encode (b.decode i)

def permutation (h : Exact b P) (g : Exact c P) : Fin b.states ≃ Fin c.states :=
  h.codec.symm.trans g.codec

theorem permutation_val (h : Exact b P) (g : Exact c P) (i : Fin b.states) :
    (permutation h g i).val = recode b c i.val := rfl

theorem recode_ok (h : Exact b P) (g : Exact c P) {i : ℕ} (hi : i < b.states) :
    recode b c i < c.states ∧ c.decode (recode b c i) = b.decode i ∧
    recode c b (recode b c i) = i := by
  obtain ⟨v,e⟩ := h.dec i hi
  obtain ⟨lo,eq⟩ := g.enc _ v
  exact ⟨lo,eq,(congrArg b.encode eq).trans e⟩

theorem equal_states (h : Exact b P) (g : Exact c P) : b.states = c.states := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (permutation h g)

variable [DecidableEq A] [DecidableEq B]

def Feasible (s : List B) (n : ℕ) (y : List B) := y.length = n ∧ compress y <+ s

def runs (s : List B) (n : ℕ) : Book B :=
  ⟨n,Runs.imageCount s n,Runs.unrank s n,Runs.rank s n⟩

def weighted (s : List (A × B)) (x : List A) : Book B :=
  let ds := Conditional.plan x
  ⟨x.length,Conditional.count s x,Conditional.unrank ds s,Conditional.rank ds s⟩

variable [Fintype B]

theorem runs_exact (s : List B) (n : ℕ) : Exact (runs s n) (Feasible s n) := by
  refine ⟨fun _ h => h.1,fun y h => Runs.rank_ok s n y ((mem_reachable _ _ _).mpr h),?_⟩
  intro i hi
  let c := Runs.codec s n
  let j : Fin (imageCount s n) := ⟨i,hi⟩
  exact ⟨(mem_reachable _ _ _).mp (c.symm j).property,congrArg Fin.val (c.apply_symm_apply j)⟩

theorem weighted_exact (s : List (A × B)) (x : List A) :
    Exact (weighted s x) (Conditional.Compat s x) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro y h
    exact Conditional.rank_ok _ s y (Conditional.plan_ok x).2
      ((Conditional.compat_plan s x y).mpr h)
  · intro i hi
    obtain ⟨v,e⟩ := Conditional.unrank_ok _ s i (Conditional.plan_ok x).2 hi
    exact ⟨(Conditional.compat_plan _ _ _).mp v,e⟩

omit [Fintype B] in
theorem feasible_compress (s : List B) (n : ℕ) (y : List B) :
    Feasible (compress s) n y ↔ Feasible s n y := by
  have e : compress y ∈ pool (compress s) (compress y).length ↔
      compress y ∈ pool s (compress y).length := by rw [pool_compress]
  apply and_congr_right
  intro _
  simpa only [mem_pool,compressed,and_true] using e

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.runs_exact
#print axioms SSM.OrderedWorkload.Wire.weighted_exact
#print axioms SSM.OrderedWorkload.Wire.recode_ok
