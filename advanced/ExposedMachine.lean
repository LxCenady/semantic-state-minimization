import ExposedSeparate
import ExposedTop

/-! The packed-loop lower bound for the three §3 read models. Public
length and all current substring counts may be consulted at every update. -/
namespace SSM.Exposed
noncomputable section
open scoped Classical
open Separation
variable {A Q J S I Y : Type} {K N : ℕ}

structure Machine (A S : Type) where
  initial : S
  next : S → ℕ → (List A → ℕ) → A → S

namespace Machine
variable (c : Machine A S)

def label (K : ℕ) (w : List A) := w.foldl
  (fun t a => (t.1++[a],c.next t.2 t.1.length (hist K t.1) a))
  (([],c.initial) : List A × S)

theorem history (w : List A) : (c.label K w).1 = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    unfold label at *
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,ih]

def state (K : ℕ) (w : List A) := (c.label K w).2

theorem update (w : List A) (a : A) :
    c.state K (w++[a]) = c.next (c.state K w) w.length (hist K w) a := by
  have h := c.history (K:=K) w
  unfold state label at *
  rw [List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,h]

theorem continuation {x y : List A} (public : Agree K x y) (eq : c.state K x = c.state K y)
    (z : List A) : c.state K (x++z) = c.state K (y++z) := by
  induction z using List.reverseRecOn with
  | nil => simpa using eq
  | append_singleton z a ih =>
    have p := public.append z
    rw [← List.append_assoc,← List.append_assoc,c.update,c.update,ih,p.1,p.2.1]

def reply (K : ℕ) (read : S → ℕ → (List A → ℕ) → Y) (w : List A) :=
  read (c.state K w) w.length (hist K w)

theorem same_reply (read : S → ℕ → (List A → ℕ) → Y)
    {x y : List A} (public : Agree K x y) (eq : c.state K x = c.state K y)
    (z : List A) : c.reply K read (x++z) = c.reply K read (y++z) := by
  have p := public.append z
  rw [reply,reply,c.continuation public eq,p.1,p.2.1]

end Machine

namespace System
variable (d : System Q A J)

def Solves (K N : ℕ) (c : Machine A S) (legal : (J → ℤ) → Y → Prop) :=
  ∃ read : S → ℕ → (List A → ℕ) → Y, ∀ w, w.length ≤ N →
    legal (d.total d.o w) (c.reply K read w)

def Value (f : J → ℤ) (v : ℤ) := ∃ i, Wins f i ∧ f i = v

def Winners (f : J → ℤ) (B : Set J) := ∀ i, i ∈ B ↔ Wins f i

def Packed (K n : ℕ) (x : I → d.Loop) :=
  (∀ i, (x i).word.length ≤ n) ∧ ∀ i j, Match K (x i).word (x j).word

variable {d} [Fintype I] [Fintype S]

theorem packed_lower {C n : ℕ} {x : I → d.Loop} (pack : d.Packed K n x)
    (R : (J → ℤ) → (J → ℤ) → Prop)
    (split : ∀ i j, i ≠ j → (x i).Test C R (x j))
    (budget : 2*n+(1+n+n)*C ≤ N)
    {c : Machine A S} {legal : (J → ℤ) → Y → Prop}
    (ok : d.Solves K N c legal)
    (apart : ∀ f g y, R f g → legal f y → ¬legal g y) :
    Fintype.card I ≤ Fintype.card S := by
  obtain ⟨read,works⟩ := ok
  let doubled (i : I) := (x i).word ++ (x i).word
  apply Fintype.card_le_of_injective (fun i => c.state K (doubled i))
  intro i j eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,len,h⟩ := split i j ne
  have l := pack.1 i
  have r := pack.1 j
  have cap := len.trans (Nat.mul_le_mul_right C
    (show 1+(x i).word.length+(x j).word.length ≤ 1+n+n by omega))
  have time (b : I) : (doubled b++z.word).length ≤ N := by
    have := pack.1 b
    simp only [doubled,List.length_append]
    omega
  have public : Agree K (doubled i) (doubled j) :=
    ((pack.2 i j).append (pack.2 i j)).1
  have e := c.same_reply read public eq z.word
  have first := works _ (time i)
  rw [e] at first
  exact apart _ _ _ h first (works _ (time j))

variable (d) [Fintype Q] [Fintype A] [Fintype J]

theorem value_bound :
    ∃ C, ∀ (n K N : ℕ) (x : I → d.Loop), d.Packed K n x →
      (∀ i j, i ≠ j → ∃ a, d.Represents a ∧ (x i).val a ≠ (x j).val a) →
      2*n+(1+n+n)*C ≤ N → ∀ c : Machine A S, d.Solves K N c Value →
      Fintype.card I ≤ Fintype.card S := by
  obtain ⟨C,h⟩ := d.separate_values
  refine ⟨C,?_⟩
  intro n K N x pack vary time c ok
  refine packed_lower pack Different ?_ time ok ?_
  · intro i j ne
    obtain ⟨a,h1,h2⟩ := vary i j ne
    exact h _ _ a h1 h2
  · rintro f g y apart ⟨i,hi,e⟩ ⟨j,hj,e'⟩
    exact apart i j hi hj (e.trans e'.symm)

/-- One linear budget works for any valid tie breaking and for returning
the complete set of winners. The reference action stays fixed. -/
theorem decision_bound [Nonempty J] :
    ∃ C, ∀ (n K N : ℕ) (x : I → d.Loop) (ref : J), d.Represents ref → d.Packed K n x →
      (∀ i j, i ≠ j → ∃ a, d.Represents a ∧
        (x i).val a - (x i).val ref ≠ (x j).val a - (x j).val ref) →
      2*n+(1+n+n)*C ≤ N → ∀ c : Machine A S,
      (d.Solves K N c Wins ∨ d.Solves K N c Winners) → Fintype.card I ≤ Fintype.card S := by
  obtain ⟨C,h⟩ := d.separate_decisions
  refine ⟨C,?_⟩
  intro n K N x ref hr pack vary time c ok
  have split (i j) (ne : i ≠ j) : (x i).Test C DisjointWinners (x j) := by
    obtain ⟨a,h1,h2⟩ := vary i j ne
    exact h _ _ a ref h1 hr h2
  rcases ok with one|all
  · exact packed_lower pack _ split time one fun _ _ i apart => apart i
  · refine packed_lower pack _ split time all ?_
    intro f g B apart wf wg
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have win : Wins f i := fun j => hi j (Finset.mem_univ _)
    exact apart i win ((wg i).mp ((wf i).mpr win))

end System
end
end SSM.Exposed
#print axioms SSM.Exposed.System.value_bound
#print axioms SSM.Exposed.System.decision_bound
