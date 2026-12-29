import TwoScaleCompute

/-! Explicit finite tables for the graph stages. The input includes
enumerations, so no classical ordering of states or letters is needed. -/
namespace SSM.TwoScale.Compute.Program
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


structure Enum (I : Type) [Fintype I] where
  items : List I
  full : ∀ i, i ∈ items
  size : items.length = Fintype.card I

structure Cache (I V : Type) where
  fallback : V
  rows : List (I × V)

def Cache.read {I V : Type} [DecidableEq I] (t : Cache I V) (i : I) : V :=
  (t.rows.lookup i).getD t.fallback

instance {I V : Type} [DecidableEq I] : CoeFun (Cache I V) (fun _ => I → V) := ⟨Cache.read⟩

def table {I V : Type} [Fintype I] (dom : Enum I) (default : V) (f : I → V) :
    Cache I V := ⟨default,dom.items.map (fun i => (i,f i))⟩

theorem table_eq {I V : Type} [DecidableEq I] [Fintype I] (dom : Enum I) (default : V)
    (f : I → V) : (table dom default f).read = f := by
  funext i
  simp [Cache.read,table,List.lookup_graph f (dom.full i)]

variable [Fintype Q] [Fintype A] (S : Enum Q) (L : Enum A)

def Enum.prod : Enum (Q × A) :=
  ⟨S.items ×ˢ L.items,fun ⟨x,y⟩ => List.mem_product.mpr ⟨S.full _,L.full _⟩,
    by simp [List.length_product,S.size,L.size]⟩

variable [DecidableEq Q] (s : Q → A → Q)

def paths : ℕ → Cache (Q × Q) (Option (List A))
  | 0 => table (S.prod S) none fun e => if e.1 = e.2 then some [] else none
  | n+1 =>
    let prev := paths n
    table (S.prod S) none fun (x,y) =>
      if x = y then some [] else
        L.items.findSome? (fun a => (prev (s x a,y)).map (a :: ·))

theorem absent (n : ℕ) (x y : Q) :
    paths S L s n (x,y) = none ↔ ¬ layer s n x y := by
  induction n generalizing x with
  | zero => simp [paths,table_eq,layer]
  | succ n ih =>
    rw [paths,table_eq,layer]
    by_cases eq : x = y
    · simp [eq]
    simp [eq,List.findSome?_eq_none_iff,L.full,ih]

theorem valid {n : ℕ} {x y : Q} {w : List A} (h : paths S L s n (x,y) = some w) :
    run s x w = y ∧ w.length ≤ n := by
  induction n generalizing x w with
  | zero =>
    simp only [paths,table_eq] at h
    split at h
    · simp_all [run]
    · contradiction
  | succ n ih =>
    rw [paths,table_eq] at h
    dsimp only at h
    split at h
    · simp_all [run]
    obtain ⟨_,a,_,_,eq,_⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨(ih hv).1,Nat.succ_le_succ (ih hv).2⟩

def access := paths S L s (Fintype.card Q - 1)

theorem access_iff (x y : Q) :
    (access S L s (x,y)).isSome = true ↔ Reach s x y := by
  rw [reach_iff,← not_iff_not]
  simp [access,absent]

def image (E : Q × Q → Bool) (e : Q × Q) :=
  (S.prod S).items.any fun (p,t) => E (p,t) && L.items.any
    (fun a => decide (s p a = e.1 ∧ s t a = e.2))

theorem image_iff {E : Q × Q → Bool} {P : Q → Q → Prop}
    (h : ∀ x y, E (x,y) = true ↔ P x y) (p t : Q) :
    image S L s E (p,t) = true ↔ imageEdge s P p t := by
  simp only [image,List.any_eq_true,Prod.exists,(S.prod S).full,L.full,true_and,
    Bool.and_eq_true,decide_eq_true_eq,h,imageEdge,← exists_and_left]

def blocks : ℕ → Cache (Q × Q) Bool
  | 0 => table (S.prod S) false fun _ => true
  | n+1 =>
    let adj := table (S.prod S) false (image S L s (blocks n))
    let r := access S S (fun p t => if adj (p,t) then t else p)
    table (S.prod S) false fun e => (r e).isSome

theorem blocks_iff (n : ℕ) (x y : Q) :
    blocks S L s n (x,y) = true ↔ Past.Block s n x y := by
  induction n generalizing x y with
  | zero => exact iff_of_true (by rw [blocks,table_eq]) (.word [] rfl x y)
  | succ n ih =>
    rw [blocks,table_eq]
    rw [table_eq,access_iff,image_closure]
    have eq : (fun p t => if image S L s (blocks S L s n) (p,t) then t else p) =
        move s (Past.Block s n) := by
      funext p t
      by_cases h : imageEdge s (Past.Block s n) p t
      · simp [move,h,(image_iff S L s ih p t).mpr h]
      · simp [move,h,mt (image_iff S L s ih p t).mp h]
    rw [eq]

end SSM.TwoScale.Compute.Program

#print axioms SSM.TwoScale.Compute.Program.blocks_iff
#print axioms SSM.TwoScale.Compute.Program.access_iff
