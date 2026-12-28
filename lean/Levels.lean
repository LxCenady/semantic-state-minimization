import Std

/- Scalar certificate for low-growth tables. Integer weights suffice after
   clearing denominators. A slot contains one prescribed matrix entry.
   A zero-weight entry imposes no relation on its two levels. -/
namespace Levels

structure Cell where
  u : Nat
  v : Nat
  a : Int
  b : Int
  entry : Int

def Valid (t : Cell) : Prop :=
  (t.a * t.b = 0 ∨ t.v ≤ t.u) ∧
  t.entry = (if t.u = t.v then t.a * t.b else 0)

def combine (l r : Cell) : Cell :=
  ⟨l.u+r.u, l.v+r.v, l.a*r.a, l.b*r.b, l.entry*r.entry⟩

theorem step (l r : Cell) (hl : Valid l) (hr : Valid r) :
    Valid (combine l r) := by
  have mul : (l.a*r.a)*(l.b*r.b) = (l.a*l.b)*(r.a*r.b) := by ac_rfl
  obtain ⟨le,eq⟩ := hl
  obtain ⟨re,er⟩ := hr
  simp only [Valid,combine,mul,eq,er]
  rcases le with le | le
  · simp [le]
  rcases re with re | re
  · simp [re]
  have iffEq : l.u + r.u = l.v + r.v ↔ l.u = l.v ∧ r.u = r.v := by omega
  constructor
  · right; omega
  · simp only [iffEq]
    by_cases a : l.u = l.v <;> by_cases b : r.u = r.v <;> simp [a,b]

def collapse : List Cell → Cell
  | [] => ⟨0,0,1,1,1⟩
  | h::t => combine h (collapse t)

theorem valid (ts : List Cell) (ok : ∀ c ∈ ts, Valid c) : Valid (collapse ts) := by
  induction ts with
  | nil => simp [collapse,Valid]
  | cons c cs ih =>
    exact step _ _ (ok c (by simp)) (ih fun x hx => ok x (by simp [hx]))

def scalarProd : List Int → Int
  | [] => 1
  | x::xs => x * scalarProd xs

theorem coordinate (ts : List Cell) (ok : ∀ c ∈ ts, Valid c) :
    scalarProd (ts.map Cell.entry) =
      if (ts.map Cell.u).sum = (ts.map Cell.v).sum then
        scalarProd (ts.map Cell.a) * scalarProd (ts.map Cell.b) else 0 := by
  have equal : collapse ts =
      ⟨(ts.map Cell.u).sum, (ts.map Cell.v).sum, scalarProd (ts.map Cell.a),
        scalarProd (ts.map Cell.b), scalarProd (ts.map Cell.entry)⟩ := by
    clear ok
    induction ts with
    | nil => rfl
    | cons c cs ih => simp [collapse,ih,combine,scalarProd]
  have cert := (valid ts ok).2
  rw [equal] at cert
  exact cert

theorem width (ts : List Nat) (h : Nat) (ok : ∀ c ∈ ts, c ≤ h) :
    ts.sum < ts.length*h+1 := by
  induction ts with
  | nil => simp
  | cons c cs ih =>
    have u := ok c (by simp)
    have v := ih (fun x hx => ok x (by simp [hx]))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

-- Exact equality of sums without cancellation, used also for each color
-- tuple in the construction on nested domains.
theorem matchesAll (ts : List (Nat × Nat)) (ok : ∀ c ∈ ts, c.2 ≤ c.1) :
    (ts.map Prod.fst).sum = (ts.map Prod.snd).sum ↔ ∀ c ∈ ts, c.1 = c.2 := by
  have order (xs : List (Nat × Nat)) (hx : ∀ c ∈ xs, c.2 ≤ c.1) :
      (xs.map Prod.snd).sum ≤ (xs.map Prod.fst).sum := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (hx v (by simp)) (ih fun x h => hx x (by simp [h]))
  induction ts with
  | nil => simp
  | cons c cs ih =>
    have small := ok c (by simp)
    have tail : ∀ v ∈ cs, v.2 ≤ v.1 := fun x h => ok x (by simp [h])
    have le := order cs tail
    have eq := ih tail
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← eq]
    omega

#print axioms step
#print axioms coordinate
#print axioms width
#print axioms matchesAll
end Levels
