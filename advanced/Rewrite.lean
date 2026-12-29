import ShortSuffix
import Distinguished

/-! A finite list of equivalent pairs suffices to run this machine.
No query to an equivalence oracle occurs during updates. The potential
bounds the number of successful rewrites, excluding rule matching. -/
namespace SSM.Rewriting
open SSM.Semantic SSM.Growth
variable {n : ℕ} {Y : Type}

abbrev Rule (n : ℕ) := Counts n × Counts n
abbrev Rules (n : ℕ) := List (Rule n)

def energy (w x : Counts n) := ∑ i, w i * x i

def Valid (f : Counts n → Y) (w : Counts n) (R : Rules n) : Prop :=
  ∀ r ∈ R, Future f r.1 r.2 ∧ mass r.2 ≤ mass r.1 ∧ energy w r.2 < energy w r.1

def Normal (R : Rules n) (x : Counts n) : Prop := ∀ r ∈ R, ¬ r.1 ≤ x

def selectRule (R : Rules n) (x : Counts n) :=
  R.find? fun r => decide (∀ i, r.1 i ≤ x i)

def reduce (R : Rules n) : ℕ → Counts n → Counts n × ℕ
  | 0, x => (x,0)
  | fuel+1, x =>
    match selectRule R x with
    | none => (x,0)
    | some r =>
      let y := reduce R fuel (r.2 + (x-r.1))
      (y.1,y.2+1)

def norm (w : Counts n) (R : Rules n) (x : Counts n) := reduce R (energy w x+1) x

theorem energy_add (w x y : Counts n) : energy w (x+y) = energy w x + energy w y := by
  simp only [energy,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem normal_iff (R : Rules n) (x : Counts n) :
    selectRule R x = none ↔ Normal R x := by
  simp only [selectRule,List.find?_eq_none,decide_eq_true_eq]
  rfl

theorem trans {f : Counts n → Y} {x y z : Counts n} (a : Future f x y)
    (b : Future f y z) : Future f x z := fun t => (a t).trans (b t)

theorem rewrite_one {f : Counts n → Y} {w : Counts n} {R : Rules n}
    (ok : Valid f w R) {x : Counts n} {r : Rule n} (pick : selectRule R x = some r) :
    let y := r.2 + (x-r.1)
    Future f x y ∧ mass y ≤ mass x ∧ energy w y < energy w x := by
  have use : decide (∀ i, r.1 i ≤ x i) = true :=
    List.find?_some (p:=fun s : Rule n => decide (∀ i, s.1 i ≤ x i)) pick
  have incl : ∀ i, r.1 i ≤ x i := of_decide_eq_true use
  obtain ⟨eq,le,lt⟩ := ok r (List.mem_of_find?_eq_some pick)
  have e : r.1 + (x-r.1) = x := funext fun i => Nat.add_sub_of_le (incl i)
  have h := extend f eq (x-r.1)
  rw [e] at h
  have a := congrArg mass e
  have b := congrArg (energy w) e
  rw [mass_add] at a
  rw [energy_add] at b
  dsimp only
  rw [mass_add,energy_add]
  exact ⟨h,by omega,by omega⟩

theorem reduce_ok {f : Counts n → Y} {w : Counts n} {R : Rules n}
    (ok : Valid f w R) (fuel : ℕ) (x : Counts n) (h : energy w x < fuel) :
    let t := reduce R fuel x
    Normal R t.1 ∧ Future f x t.1 ∧ mass t.1 ≤ mass x ∧
      t.2 + energy w t.1 ≤ energy w x := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    rw [reduce]
    cases e : selectRule R x with
    | none => exact ⟨(normal_iff R x).mp e,fun _ => rfl,le_rfl,by simp⟩
    | some r =>
      obtain ⟨a,b,c⟩ := rewrite_one ok e
      obtain ⟨s,p,q,d⟩ := ih (r.2 + (x-r.1)) (by omega)
      exact ⟨s,trans a p,q.trans b,by dsimp only; omega⟩

theorem norm_ok {f : Counts n → Y} {w : Counts n} {R : Rules n}
    (ok : Valid f w R) (x : Counts n) :
    let t := norm w R x
    Normal R t.1 ∧ Future f x t.1 ∧ mass t.1 ≤ mass x ∧
      t.2 + energy w t.1 ≤ energy w x :=
  reduce_ok ok _ x (Nat.lt_succ_self _)

def update (w : Counts n) (R : Rules n) (x : Counts n) (a : Fin n) :=
  (norm w R (x + hist [a])).1

def state (w : Counts n) (R : Rules n) (u : Word n) :=
  u.foldl (update w R) 0

/-- Work is an audit statistic. It is excluded from the online state. -/
def work (w : Counts n) (R : Rules n) (u : Word n) :=
  (u.foldl (fun s a =>
    let t := norm w R (s.1 + hist [a])
    (t.1, s.2+t.2)) ((0,0) : Counts n × ℕ)).2

theorem work_append (w : Counts n) (R : Rules n) (u : Word n) (a : Fin n) :
    work w R (u++[a]) = work w R u + (norm w R (state w R u + hist [a])).2 := by
  let step := fun (s : Counts n × ℕ) (i : Fin n) =>
    let t := norm w R (s.1 + hist [i])
    (t.1,s.2+t.2)
  have inv : (u.foldl step (0,0)).1 = state w R u := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton v i ih =>
      change (v.foldl step (0,0)).1 = v.foldl (update w R) 0 at ih
      simp only [state,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change update w R (v.foldl step (0,0)).1 i = _
      rw [ih]
  rw [← inv]
  simp only [work,List.foldl_append,List.foldl_cons,List.foldl_nil,step]

theorem stream_ok {f : Counts n → Y} {w : Counts n} {R : Rules n}
    (ok : Valid f w R) (u : Word n) :
    Normal R (state w R u) ∧ Future f (hist u) (state w R u) ∧
    mass (state w R u) ≤ u.length ∧
    work w R u + energy w (state w R u) ≤ energy w (hist u) := by
  induction u using List.reverseRecOn with
  | nil =>
    have zero : hist ([] : Word n) = 0 := by ext; simp [hist]
    have no : Normal R 0 := by
      intro r hr le
      have h := (ok r hr).2.2
      have eq : r.1 = 0 := le_antisymm le (fun _ => Nat.zero_le _)
      simp [eq,energy] at h
    rw [zero]
    exact ⟨no,fun _ => rfl,by simp [state,mass],by simp [state,work]⟩
  | append_singleton u i ih =>
    obtain ⟨_,rel,small,bound⟩ := ih
    obtain ⟨a,b,c,d⟩ := norm_ok ok (state w R u + hist [i])
    rw [mass_add,mass_hist,List.length_singleton] at c
    rw [energy_add] at d
    have step : state w R (u++[i]) = (norm w R (state w R u + hist [i])).1 := by
      simp only [state,List.foldl_append,List.foldl_cons,List.foldl_nil,update]
    rw [step,hist_append,List.length_append,List.length_singleton,work_append,energy_add]
    exact ⟨a,trans (extend f rel _) b,by omega,by omega⟩

theorem correct {f : Counts n → Y} {w : Counts n} {R : Rules n}
    (ok : Valid f w R) (u : Word n) : f (state w R u) = f (hist u) := by
  simpa using ((stream_ok ok u).2.1 0).symm

theorem total_work {f : Counts n → Y} {w : Counts n} {R : Rules n}
    (ok : Valid f w R) (u : Word n) :
    work w R u ≤ Finset.univ.sup w * u.length := by
  have upper : energy w (hist u) ≤ Finset.univ.sup w * mass (hist u) := by
    rw [mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_right _ (Finset.le_sup (f:=w) (Finset.mem_univ i))
  rw [mass_hist] at upper
  exact (Nat.le_add_right _ _).trans ((stream_ok ok u).2.2.2.trans upper)

end SSM.Rewriting
#print axioms SSM.Rewriting.stream_ok
#print axioms SSM.Rewriting.total_work
