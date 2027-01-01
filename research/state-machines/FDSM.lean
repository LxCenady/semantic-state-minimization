import FdstCore
import E84Projection

/-! Conditional communication for a *prescribed* canonical state map.
The sender sees the true input. The receiver sees a state, an action and
an index in a fixed-size alphabet depending on this state and action.
No clock, transcript, other readings or assumptions about later actions. -/
open Finset
namespace FDSM

variable {X A S T Y : Type}

def targets [Fintype X] [DecidableEq S] [DecidableEq T]
    (z : X → S) (f : X → A → T) (s : S) (a : A) : Finset T :=
  (univ.filter fun x => z x = s).image fun x => f x a

def Wires (z : X → S) (f : X → A → T) (b : S → A → ℕ) : Prop :=
  ∃ send : X → A → ℕ, ∃ recv : S → A → ℕ → T, ∀ x a,
    send x a < 2^(b (z x) a) ∧ recv (z x) a (send x a) = f x a

/-- Covers both a change of state representation and an ordinary update. -/
theorem wires_iff [Fintype X] [DecidableEq S] [DecidableEq T] [Inhabited T]
    (z : X → S) (f : X → A → T) (b : S → A → ℕ) :
    Wires z f b ↔ ∀ s a, E84.bits (targets z f s a).card ≤ b s a := by
  classical
  constructor
  · rintro ⟨send,recv,h⟩ s a
    rw [E84.fits]
    refine le_trans (card_le_card (t := (range (2^(b s a))).image (recv s a)) ?_)
      (card_image_le.trans (by simp))
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hs := (mem_filter.mp hx).2
    subst s
    exact mem_image.mpr ⟨send x a, mem_range.mpr (h x a).1, (h x a).2⟩
  · intro h
    have ok : ∀ s a, E84.EncodableAt (targets z f s a) (b s a) :=
      fun s a => (E84.encodable_iff _ _).mpr (h s a)
    unfold E84.EncodableAt at ok
    choose enc dec good using ok
    have ok' : ∀ x a, f x a ∈ targets z f (z x) a :=
      fun x a => mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    refine ⟨fun x a => (enc (z x) a ⟨_,ok' x a⟩).val,
      fun s a i => if hi : i < 2^(b s a) then (dec s a ⟨i,hi⟩).getD default
                    else default, ?_⟩
    intro x a
    refine ⟨(enc (z x) a ⟨_,ok' x a⟩).isLt, ?_⟩
    simp only [dif_pos (enc (z x) a ⟨_,ok' x a⟩).isLt, Fin.eta, good, Option.getD_some]

/-- Only the source advances the full underlying state. -/
def packets (step : X → A → X) (send : X → A → ℕ) (x : X) : List A → List (A × ℕ)
  | [] => []
  | a :: w => (a,send x a) :: packets step send (step x a) w

def listen (recv : S → A → ℕ → S) (s : S) : List (A × ℕ) → S
  | [] => s
  | (a,i) :: w => listen recv (recv s a i) w

def Online (step : X → A → X) (z : X → S) (b : S → A → ℕ) : Prop :=
  ∃ send : X → A → ℕ, ∃ recv : S → A → ℕ → S,
    (∀ x a, send x a < 2^(b (z x) a)) ∧
    ∀ x w, listen recv (z x) (packets step send x w) = z (FutureObs.run step x w)

/-- A single family of one-step codes suffices at *all* lengths. -/
theorem online_step (step : X → A → X) (z : X → S) (b : S → A → ℕ) :
    Online step z b ↔ Wires z (fun x a => z (step x a)) b := by
  constructor
  · rintro ⟨send,recv,cost,h⟩
    exact ⟨send,recv,fun x a => ⟨cost x a, h x [a]⟩⟩
  · rintro ⟨send,recv,h⟩
    refine ⟨send,recv,fun x a => (h x a).1, ?_⟩
    intro x w
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      simp only [packets, listen, FutureObs.run, (h x a).2, ih]

theorem online_iff [Fintype X] [DecidableEq S] [Inhabited S]
    (step : X → A → X) (z : X → S) (b : S → A → ℕ) :
    Online step z b ↔ ∀ s a,
      E84.bits (targets z (fun x a => z (step x a)) s a).card ≤ b s a :=
  (online_step _ _ _).trans (wires_iff _ _ _)

/-- A necessary space bound that does not restrict the candidate storage
to cuts, ranks, or even to a symmetric representation. Apply to one
current-observation fibre at a time, with a different action in each. -/
theorem visible_bound [DecidableEq S] [DecidableEq Y]
    (step : X → A → X) (z : X → S) (obs : X → Y)
    (read : S → Y) (localRead : ∀ x, read (z x) = obs x)
    (b : ℕ) (h : Online step z (fun _ _ => b)) (W : Finset X) (a : A) :
    (W.image (fun x => obs (step x a))).card ≤ (W.image z).card * 2^b := by
  obtain ⟨send,recv,ok⟩ := (online_step _ _ _).mp h
  let candidates := (W.image z) ×ˢ range (2^b)
  let g (s : S × ℕ) := read (recv s.1 a s.2)
  refine le_trans (card_le_card (t := candidates.image g) ?_)
    (card_image_le.trans (by simp [candidates]))
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨(z x,send x a), mem_product.mpr
    ⟨mem_image_of_mem z hx,mem_range.mpr (ok x a).1⟩,
    (congrArg read (ok x a).2).trans (localRead _)⟩

/-- An autonomous exact client cannot merge worlds with distinct futures. -/
theorem offline_necessary (step : X → A → X) (z : X → S) (obs : X → Y)
    (read : S → Y) (localRead : ∀ x, read (z x) = obs x)
    (h : Online step z (fun _ _ => 0)) {x y} (same : z x = z y) :
    FutureObs.Same step obs x y := by
  obtain ⟨send,recv,ok⟩ := (online_step _ _ _).mp h
  have eqn : ∀ u a, z (step u a) = recv (z u) a 0 := by
    intro u a
    have zero : send u a = 0 := by simpa using (ok u a).1
    exact (zero ▸ (ok u a).2).symm
  exact FutureObs.necessary step obs z (fun s a => recv s a 0) read eqn
    (fun u => (localRead u).symm) same

/-- The behavior itself is an autonomous realization, without an oracle. -/
theorem offline_sufficient (step : X → A → X) (obs : X → Y) :
    Online step (FutureObs.behavior step obs) (fun _ _ => 0) := by
  apply (online_step _ _ _).mpr
  exact ⟨fun _ _ => 0, fun s a _ => fun u => s (a :: u),
    fun _ _ => ⟨by simp, rfl⟩⟩

#print axioms wires_iff
#print axioms online_step
#print axioms online_iff
#print axioms visible_bound
#print axioms offline_necessary
#print axioms offline_sufficient
end FDSM
