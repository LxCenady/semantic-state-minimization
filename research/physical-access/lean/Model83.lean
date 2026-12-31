import Weighted83
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Lattice

/-!
Finite one-bank data, jointly installed across K independent banks.
A resident state is one fixed-width word. The adaptive sender sees the
header then reads one page at a time. The precommitted sender sees the
header and a mask revealing only the pages selected from state and index.
In both cases the decoder receives exactly a b-bit word, index and state.
-/

noncomputable section
open scoped Classical

namespace E83.Model
open Finset

abbrev Word (b : ℕ) := Fin (2^b)

inductive Tree (P V M : Type) where
  | stop (m : M)
  | read (page : P) (next : V → Tree P V M)

variable {P V M : Type}

/-- Repeated reads count once in the terminal path. A new read may depend
on the entire earlier trace through the choice of a subtree. -/
def run (v : P → V) : Tree P V M → Finset P × M
  | .stop m => (∅, m)
  | .read p k =>
    let rest := run v (k (v p))
    (insert p rest.1, rest.2)

def mask (A : Finset P) (v : P → V) (p : P) : Option V :=
  if p ∈ A then some (v p) else none

/-- Replay uses only the masked pages. Encountering a missing page stops
the replay before any dependent read can be attempted. -/
def replay (v : P → Option V) : Tree P V M → Option M
  | .stop m => some m
  | .read p k => (v p).bind fun x => replay v (k x)

theorem replay_iff (A : Finset P) (v : P → V) (u : Tree P V M) :
    replay (mask A v) u =
      if (run v u).1 ⊆ A then some (run v u).2 else none := by
  induction u with
  | stop m => simp [run, replay]
  | read p k ih =>
    by_cases hp : p ∈ A
    · rw [replay, show mask A v p = some (v p) by simp [mask, hp]]
      simpa only [Option.bind_some, run, insert_subset_iff, hp, true_and] using ih (v p)
    · simp [run, replay, mask, insert_subset_iff, hp]

/-- A fixed path can be read even if its contents are ignored. -/
theorem fixed_tree (A : Finset P) (m : M) :
    ∃ u : Tree P V M, ∀ v, run v u = (A, m) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨.stop m, fun _ => rfl⟩
  | @insert p A _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨.read p (fun _ => u), fun v => by simp [run, hu]⟩

/-- X may encode arbitrary correlations between pages, header and target.
All maps are public and independent of the installed instance. -/
structure Task where
  X : Type
  H : Type
  P : Type
  V : Type
  Y : Type
  I : Type
  J : Type
  [xfin : Fintype X]
  [hfin : Fintype H]
  [pfin : Fintype P]
  [vfin : Fintype V]
  [yfin : Fintype Y]
  [ifin : Fintype I]
  [jfin : Fintype J]
  [xlive : Nonempty X]
  [ilive : Nonempty I]
  [jlive : Nonempty J]
  header : X → H
  data : X → P → V
  target : X → Y
  pages : I → Finset P
  path : J → Finset P

attribute [instance] Task.xfin Task.hfin Task.pfin Task.vfin Task.yfin Task.ifin Task.jfin
  Task.xlive Task.ilive Task.jlive

/-- The number of named paths is bounded. Repeated path names can be removed
without changing the family. The guarantee is a genuine real mixed plan. -/
def Allowed (T : Task) (N : ℕ) (ρ : ℝ) : Prop :=
  Fintype.card T.J ≤ N ∧ Weighted.Guarantee (fun p j => T.path j ⊆ T.pages p) ρ

abbrev DB (T : Task) (K : ℕ) := Fin K → T.X

/-- The path restriction is required on every actual installed input.
A tree receives no other bank's data and no unbilled state. -/
structure Adaptive (T : Task) (K b : ℕ) (C : Type) where
  install : DB T K → C
  tree : C → Fin K → T.H → Tree T.P T.V (Word b)
  out : C → Fin K → Word b → T.Y
  legal : ∀ z i, ∃ j,
    (run (T.data (z i)) (tree (install z) i (T.header (z i)))).1 = T.path j
  ok : ∀ z i, out (install z) i
    (run (T.data (z i)) (tree (install z) i (T.header (z i)))).2 = T.target (z i)

/-- A plan depends only on resident state and the requested bank. The
sender cannot inspect the original input or an unselected page. -/
structure Pre (T : Task) (K b : ℕ) (C : Type) where
  install : DB T K → C
  plan : C → Fin K → T.I
  send : C → Fin K → T.H → (T.P → Option T.V) → Word b
  out : C → Fin K → Word b → T.Y
  ok : ∀ z i, out (install z) i (send (install z) i (T.header (z i))
    (mask (T.pages (plan (install z) i)) (T.data (z i)))) = T.target (z i)

variable {T : Task} {K b S : ℕ} {C : Type}

/-- Encode a finite set of abstract labels into fixed-width bit words. -/
theorem packing [Fintype C] [Nonempty C] (h : Fintype.card C ≤ 2^S) :
    ∃ (enc : C → Word S) (dec : Word S → C), ∀ c, dec (enc c) = c := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Word S) by simpa only [Word, Fintype.card_fin] using h)
  exact ⟨e, Function.invFun e, Function.leftInverse_invFun e.injective⟩

theorem pack_pre [Fintype C] [Nonempty C] (p : Pre T K b C) (h : Fintype.card C ≤ 2^S) :
    Nonempty (Pre T K b (Word S)) := by
  obtain ⟨e, d, hd⟩ := packing h
  refine ⟨⟨fun z => e (p.install z), fun c => p.plan (d c), fun c => p.send (d c),
      fun c => p.out (d c), ?_⟩⟩
  intro z i
  simpa only [hd] using p.ok z i

/-- Both minima are over nonempty sets. Storing all answers is always legal. -/
theorem ad_exists (T : Task) (K b : ℕ) : ∃ S, Nonempty (Adaptive T K b (Word S)) := by
  letI : Nonempty T.Y := ⟨T.target (Classical.choice T.xlive)⟩
  obtain ⟨e, d, hd⟩ := packing (C := Fin K → T.Y)
    (Nat.lt_two_pow_self (n := Fintype.card (Fin K → T.Y))).le
  obtain ⟨u, hu⟩ := fixed_tree (V := T.V) (T.path (Classical.choice T.jlive)) (0 : Word b)
  refine ⟨_, ⟨⟨fun z => e (fun i => T.target (z i)), fun _ _ _ => u,
    fun c i _ => d c i, ?_, ?_⟩⟩⟩
  · exact fun z i => ⟨Classical.choice T.jlive, congrArg Prod.fst (hu (T.data (z i)))⟩
  · exact fun z i => congrFun (hd (fun j => T.target (z j))) i

/-- Freeze all K original replies into the cache. This gives a uniform
upper bound even if a plan cannot cover every adaptive path. -/
theorem store_replies (a : Adaptive T K b (Word S)) :
    Nonempty (Pre T K b (Word (S + K*b))) := by
  let message := fun (z : DB T K) (i : Fin K) =>
    (run (T.data (z i)) (a.tree (a.install z) i (T.header (z i)))).2
  let p : Pre T K b (Word S × (Fin K → Word b)) :=
    ⟨fun z => (a.install z, message z), fun _ _ => Classical.choice T.ilive,
      fun c i _ _ => c.2 i, fun c => a.out c.1, a.ok⟩
  apply pack_pre p
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  simp only [Word, Fintype.card_fin, ← pow_mul, ← pow_add, Nat.mul_comm b K, le_refl]

/-- Install the index of one public covering schedule together with the
original adaptive state. Each bank locally replays its own tree. -/
theorem store_schedule (a : Adaptive T K b (Word S))
    (D : Finset (Fin K → T.I))
    (cov : ∀ x : Fin K → T.J, ∃ p ∈ D, ∀ i, T.path (x i) ⊆ T.pages (p i)) :
    Nonempty (Pre T K b (Word (S + Nat.clog 2 D.card))) := by
  choose trace realizes using a.legal
  choose plan legal covers using cov
  letI : Nonempty ↥D := ⟨⟨plan (fun _ => Classical.choice T.jlive), legal _⟩⟩
  let cache := fun z => (a.install z, (⟨plan (trace z), legal _⟩ : ↥D))
  have protocol : Nonempty (Pre T K b (Word S × ↥D)) := by
    refine ⟨⟨cache, fun c i => c.2.val i,
      fun c i h v => (replay v (a.tree c.1 i h)).getD 0, fun c => a.out c.1, ?_⟩⟩
    intro z i
    have hs : (run (T.data (z i)) (a.tree (a.install z) i (T.header (z i)))).1 ⊆
        T.pages (plan (trace z) i) := by
      rw [realizes]
      exact covers (trace z) i
    dsimp only [cache]
    rw [replay_iff, if_pos hs]
    exact a.ok z i
  obtain ⟨p⟩ := protocol
  apply pack_pre p
  simp only [Fintype.card_prod, Fintype.card_coe, Word, Fintype.card_fin, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

def adBits (T : Task) (K b : ℕ) : ℕ := Nat.find (ad_exists T K b)

theorem ad_opt (T : Task) (K b : ℕ) : Nonempty (Adaptive T K b (Word (adBits T K b))) :=
  Nat.find_spec (ad_exists T K b)

theorem pre_exists (T : Task) (K b : ℕ) : ∃ S, Nonempty (Pre T K b (Word S)) := by
  obtain ⟨a⟩ := ad_opt T K b
  exact ⟨_, store_replies a⟩

def preBits (T : Task) (K b : ℕ) : ℕ := Nat.find (pre_exists T K b)

theorem pre_opt (T : Task) (K b : ℕ) : Nonempty (Pre T K b (Word (preBits T K b))) :=
  Nat.find_spec (pre_exists T K b)

theorem ad_min (h : Nonempty (Adaptive T K b (Word S))) : adBits T K b ≤ S :=
  Nat.find_min' (ad_exists T K b) h

theorem pre_min (h : Nonempty (Pre T K b (Word S))) : preBits T K b ≤ S :=
  Nat.find_min' (pre_exists T K b) h

/-- Natural subtraction takes the positive part. -/
def gap (T : Task) (K b : ℕ) : ℕ := preBits T K b - adBits T K b

theorem full_bound (T : Task) (K b : ℕ) : gap T K b ≤ K * b := by
  obtain ⟨a⟩ := ad_opt T K b
  exact Nat.sub_le_iff_le_add'.mpr (pre_min (store_replies a))

theorem plan_bound {N : ℕ} {ρ : ℝ} (allowed : Allowed T N ρ) (hr : 0 < ρ)
    (t m : ℕ) (ht : 0 < t)
    (cost : 1 ≤ (t : ℝ) * ρ^K) (size : N^K < 2^m) :
    gap T K b ≤ Nat.clog 2 (t * m) := by
  obtain ⟨a⟩ := ad_opt T K b
  obtain ⟨D, hd, cov⟩ := Weighted.plan_book allowed.2 hr.le K t m ht cost
    (lt_of_le_of_lt (Nat.pow_le_pow_left allowed.1 K) size)
  apply le_trans (Nat.sub_le_iff_le_add'.mpr (pre_min (store_schedule a D cov)))
  exact (Nat.le_pow_iff_clog_le (by decide)).mp
    (hd.trans (Nat.le_pow_clog (by decide) _))

end E83.Model

#print axioms E83.Model.replay_iff
#print axioms E83.Model.fixed_tree
#print axioms E83.Model.packing
#print axioms E83.Model.pack_pre
#print axioms E83.Model.ad_exists
#print axioms E83.Model.store_replies
#print axioms E83.Model.store_schedule
#print axioms E83.Model.ad_opt
#print axioms E83.Model.pre_exists
#print axioms E83.Model.pre_opt
#print axioms E83.Model.ad_min
#print axioms E83.Model.pre_min
#print axioms E83.Model.full_bound
#print axioms E83.Model.plan_bound
