import Blocks

/-!
A physical page constraint separates arbitrary coding from selecting raw bits.

The four independent blocks are indexed by (page, within-page offset):
P = (a,x), Q = (b,y), with false denoting P and true denoting Q.
Query false asks for (a,y), and query true asks for (b,x). The answer
must be exact. A local rule can use the cache and query to choose one
physical page. The only transfer is that page's 2w bits in fixed order.
Ignoring a read models protocols making no read. There is no sender
that can choose the page based on additional, uncached information.
-/

namespace E82.PageGap
open E82.Blocks

abbrev Input (w : ℕ) := (Bool × Bool) → Bits w
abbrev Pair (w : ℕ) := Bool → Bits w
abbrev Position (w : ℕ) := (Bool × Bool) × Fin w

variable {w S : ℕ}

def page (z : Input w) (p : Bool) : Pair w := fun e => z (p, e)

def demand (z : Input w) (r : Bool) : Pair w := fun e => z (r ^^ e, e)

/-- A page is sent as an actual fixed-length bit string. -/
def cell (w : ℕ) : Fin (2 * w) ≃ Bool × Fin w :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))

def pack (v : Pair w) : Bits (2 * w) := fun j =>
  v ((cell w) j).1 ((cell w) j).2

def unpack (s : Bits (2 * w)) : Pair w := fun e j => s ((cell w).symm (e, j))

theorem unpack_pack (v : Pair w) : unpack (pack v) = v := by
  funext e j
  simp only [pack, unpack, Equiv.apply_symm_apply]

/-- The query and cache suffice to compute which page was read, so passing
that index to the decoder separately would give no extra information. -/
def Serves (store : Input w → Bits S) : Prop :=
  ∃ (choose : Bits S → Bool → Bool) (decode : Bits S → Bool → Bits (2 * w) → Pair w),
    ∀ z r, decode (store z) r (pack (page z (choose (store z) r))) = demand z r

/-- Cache a XOR b, then obtain (b,y) for query false or (a,x) for true. -/
def xorStore (z : Input w) : Bits w := fun j => z (false, false) j ^^ z (true, false) j

def xorDecode (s : Bits w) (_ : Bool) (v : Bits (2 * w)) : Pair w :=
  fun e j => if e then unpack v true j else s j ^^ unpack v false j

theorem xor_correct (z : Input w) (r : Bool) :
    xorDecode (xorStore z) r (pack (page z (!r))) = demand z r := by
  funext e j
  cases r <;> cases e <;>
    simp [xorDecode, xorStore, unpack_pack, page, demand]
  cases z (false, false) j <;> cases z (true, false) j <;> rfl

theorem xor_serves (w : ℕ) : Serves (@xorStore w) :=
  ⟨fun _ r => !r, xorDecode, xor_correct⟩

/-- For query false, one physical page and the answer together expose
three blocks. The indicated spare block completes the input. -/
theorem complete_input {x y : Input w} (p : Bool)
    (hp : page x p = page y p) (hr : demand x false = demand y false)
    (hs : x (!p, p) = y (!p, p)) : x = y := by
  funext ⟨i, j⟩
  cases p <;> cases i <;> cases j <;>
    first | exact congrFun hp false | exact congrFun hp true
          | exact congrFun hr false | exact congrFun hr true | exact hs

/-- The lower bound allows even cache-dependent page selection. The spare
block is used only by the injectivity proof, never by the decoder. -/
theorem coded_lower {store : Input w → Bits S} (h : Serves store) : w ≤ S := by
  obtain ⟨choose, decode, ok⟩ := h
  let p := fun z => choose (store z) false
  let t := fun z => (store z, pack (page z (p z)), z (!(p z), p z))
  have hi : Function.Injective t := by
    intro x y he
    have hc : store x = store y := congrArg Prod.fst he
    have hq : p x = p y := congrArg (fun s => choose s false) hc
    have hp : pack (page x (p x)) = pack (page y (p y)) :=
      congrArg (fun v => v.2.1) he
    have hs : x (!(p x), p x) = y (!(p y), p y) := congrArg (fun v => v.2.2) he
    apply complete_input (p x)
    · rw [← hq] at hp
      simpa only [unpack_pack] using congrArg unpack hp
    · rw [← ok x false, ← ok y false]
      change decode (store x) false (pack (page x (p x))) =
        decode (store y) false (pack (page y (p y)))
      rw [hp, hc]
    · rwa [← hq] at hs
  have hc := Fintype.card_le_of_injective t hi
  simp only [Input, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul, ← pow_add] at hc
  have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  omega

theorem coded_min (w : ℕ) : IsLeast {S | ∃ store : Input w → Bits S, Serves store} w := by
  refine ⟨⟨xorStore, xor_serves w⟩, ?_⟩
  rintro _ ⟨_, h⟩
  exact coded_lower h

/-- Each output slot copies a fixed input bit. Padding and repeats are allowed. -/
abbrev Slots (w S : ℕ) := Fin S → Option (Position w)

def select (slots : Slots w S) (z : Input w) : Bits S := fun j =>
  match slots j with
  | none => false
  | some u => z u.1 u.2

/-- Storing a and b verbatim suffices. -/
def firstSlots (w : ℕ) : Slots w (2 * w) := fun j =>
  some ((((cell w) j).1, false), ((cell w) j).2)

theorem firstSlots_serves (w : ℕ) : Serves (select (firstSlots w)) := by
  refine ⟨fun _ r => !r, fun s r v e => if e then unpack v true else unpack s r, ?_⟩
  intro z r
  have h : select (firstSlots w) z = pack (fun p => z (p, false)) := rfl
  rw [h]
  funext e
  cases e <;> simp [unpack_pack, demand, page]

/-- The unique required block on the page not read. -/
def unseen (r p : Bool) : Bool × Bool := (!p, r == p)

theorem demand_unseen (z : Input w) (r p : Bool) :
    demand z r (r == p) = z (unseen r p) := by
  cases r <;> cases p <;> rfl

/-- Each of the four blocks is requested by exactly one of the two queries. -/
theorem unseen_owner (r p : Bool) : ((unseen r p).1 ^^ (unseen r p).2) = r := by
  cases r <;> cases p <;> rfl

def blank (w : ℕ) : Input w := fun _ _ => false

def spike (u : Position w) : Input w := fun d j => decide ((d, j) = u)

/-- A bit omitted by the cache can be toggled without changing the stored word. -/
theorem omitted_unchanged (slots : Slots w S) (u : Position w)
    (homit : ¬ ∃ j, slots j = some u) :
    select slots (spike u) = select slots (blank w) := by
  funext j
  unfold select
  cases hj : slots j with
  | none => rfl
  | some v =>
    have hne : v ≠ u := fun e => homit ⟨j, hj.trans (congrArg some e)⟩
    simp [spike, blank, hne]

/-- With the cache and page choice fixed on the all-zero input, the unread
required bits must all occur in the slot list. An omitted bit yields a
second input with the same cache, hence the same page choice and reply. -/
theorem raw_witness {slots : Slots w S} (h : Serves (select slots)) :
    ∃ p : Bool → Bool, ∀ r j, ∃ k, slots k = some (unseen r (p r), j) := by
  obtain ⟨choose, decode, ok⟩ := h
  let p := choose (select slots (blank w))
  refine ⟨p, ?_⟩
  intro r j
  by_contra homit
  let u : Position w := (unseen r (p r), j)
  have hc := omitted_unchanged slots u homit
  have hp : page (spike u) (p r) = page (blank w) (p r) := by
    funext e k
    simp [page, spike, blank, u, unseen]
  have he : demand (spike u) r = demand (blank w) r := by
    rw [← ok (spike u) r, ← ok (blank w) r, hc]
    exact congrArg (fun v => decode (select slots (blank w)) r (pack v)) hp
  have hf := congrFun he (r == p r)
  rw [demand_unseen, demand_unseen] at hf
  have hb := congrFun hf j
  simp [spike, blank, u] at hb

/-- At least 2w distinct raw storage slots are required, even if which page
is read depends on the cache. -/
theorem raw_lower {slots : Slots w S} (h : Serves (select slots)) : 2 * w ≤ S := by
  obtain ⟨p, hp⟩ := raw_witness h
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice
    (fun u : Bool × Fin w => hp u.1 u.2)
  have hi : Function.Injective f := by
    rintro ⟨r, j⟩ ⟨t, k⟩ he
    have hpos := Option.some.inj
      (((hf (r, j)).symm.trans (congrArg slots he)).trans (hf (t, k)))
    have hr : r = t := by
      have hh : unseen r (p r) = unseen t (p t) := congrArg Prod.fst hpos
      rw [← unseen_owner r (p r), hh, unseen_owner]
    have hjk : j = k := congrArg Prod.snd hpos
    exact Prod.ext hr hjk
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

theorem raw_min (w : ℕ) :
    IsLeast {S | ∃ slots : Slots w S, Serves (select slots)} (2 * w) := by
  refine ⟨⟨firstSlots w, firstSlots_serves w⟩, ?_⟩
  rintro _ ⟨_, h⟩
  exact raw_lower h

theorem separation (hw : 0 < w) :
    Serves (@xorStore w) ∧ ∀ slots : Slots w w, ¬ Serves (select slots) := by
  refine ⟨xor_serves w, fun _ h => ?_⟩
  have := raw_lower h
  omega

end E82.PageGap

#print axioms E82.PageGap.unpack_pack
#print axioms E82.PageGap.xor_correct
#print axioms E82.PageGap.xor_serves
#print axioms E82.PageGap.complete_input
#print axioms E82.PageGap.coded_lower
#print axioms E82.PageGap.coded_min
#print axioms E82.PageGap.firstSlots_serves
#print axioms E82.PageGap.demand_unseen
#print axioms E82.PageGap.unseen_owner
#print axioms E82.PageGap.omitted_unchanged
#print axioms E82.PageGap.raw_witness
#print axioms E82.PageGap.raw_lower
#print axioms E82.PageGap.raw_min
#print axioms E82.PageGap.separation
