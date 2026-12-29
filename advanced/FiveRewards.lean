import VectorDefect

/-! The ten-state binary transducer in Example 3. -/
namespace SSM.FiveRewards
open SSM.Certificates SSM.CycleDefect SSM.VectorDefect SSM.RationalKernel

inductive Suffix where
  | zz | zo | oz | even | odd
  deriving Fintype, DecidableEq, Repr
open Suffix

abbrev Q := Suffix × Bool
abbrev Word := List Bool
abbrev Vec := Fin 5 → ℚ
def initial : Q := (zz,false)

def last : Suffix → Bool
  | zz | oz => false
  | _ => true

def ten : Suffix → Bool
  | oz => true
  | _ => false

def pending : Suffix → Bool
  | zo | odd => true
  | _ => false

def advance (s : Suffix) (a : Bool) : Suffix :=
  if a then
    if last s then (if pending s then even else odd) else zo
  else if last s then oz else zz

def step (p : Q) (a : Bool) : Q := (advance p.1 a,!p.2)

def inc (p : Q) (a : Bool) : Fin 5 → ℕ :=
  if a then ![1,(last p.1).toNat,(ten p.1).toNat,(pending p.1).toNat,p.2.toNat] else 0

def reward (p : Q) (a : Bool) (i : Fin 5) : ℤ := inc p a i

def w (p : Q) (a : Bool) : Vec := asRat 5 (reward p a)

theorem cardinality : Fintype.card Q = 10 := by decide

def seed : Suffix → Word
  | zz => []
  | zo => [true]
  | oz => [true,false]
  | even => [true,true]
  | odd => [true,true,true]

def route (x y : Q) : Word :=
  let v := seed y.1
  if (v.foldl step (zz,x.2)).2 = y.2 then [false,false] ++ v
  else [false,false,false] ++ v

theorem route_ok (x y : Q) : (route x y).foldl step x = y := by
  rcases x with ⟨s,t⟩
  rcases y with ⟨u,v⟩
  cases s <;> cases t <;> cases u <;> cases v <;> rfl

theorem connected : Connected step := fun x y => ⟨_,route_ok x y⟩

theorem next_last (s : Suffix) (a : Bool) : last (advance s a) = a := by
  cases s <;> cases a <;> rfl

theorem next_ten (s : Suffix) (a : Bool) :
    ten (advance s a) = (last s && !a) := by cases s <;> cases a <;> rfl

theorem next_pending (s : Suffix) (a : Bool) :
    pending (advance s a) = (a && !pending s) := by cases s <;> cases a <;> rfl

def value (p : Q) : Word → Fin 5 → ℕ
  | [] => 0
  | a::v => inc p a + value (step p a) v

theorem path_value (p : Q) (v : Word) (i : Fin 5) :
    path step reward p v i = (value p v i : ℚ) := by
  induction v generalizing p with
  | nil => simp [path,value]
  | cons a v ih => simp [path,value,ih,asRat,reward]

theorem value_append (p : Q) (u v : Word) :
    value p (u++v) = value p u + value (run step p u) v := by
  induction u generalizing p with
  | nil => simp [run,value]
  | cons a u ih => simp only [List.cons_append,value,ih,run,add_assoc]

def state := run step initial
def total := value initial

theorem state_push (v : Word) (a : Bool) : state (v++[a]) = step (state v) a := by
  rw [state,run_append]
  rfl

theorem total_push (v : Word) (a : Bool) (i : Fin 5) :
    total (v++[a]) i = total v i + inc (state v) a i := by
  simp [total,state,value_append,value]

end SSM.FiveRewards
#print axioms SSM.FiveRewards.connected
#print axioms SSM.FiveRewards.path_value
