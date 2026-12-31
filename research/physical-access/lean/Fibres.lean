import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Log

/-!
One-shot, zero-error storage/communication tradeoff on finite histories.

The old state R and one common cache C are available before the public
query index i is chosen. The sender may inspect the whole history h.
For the selected query the receiver gets exactly b i bits in addition
to (i, R h, C h). It gets no other history-dependent information.
The outputs can have different types, including whole future behaviors.
Neither query indices nor output types need be finite. Nonempty output
types are used only to totalize decoders on unused inputs.

The counting bounds for every finite subfamily are necessary. The
exact criterion for designing a cache is a simultaneous box cover of
the joint answer image in each old-state fibre. No assumption of
independent coordinates, raw caching or linear coding is made.
-/

noncomputable section
open scoped Classical

namespace E82.Fibres

abbrev Bits (n : ℕ) := Fin n → Bool

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  unfold Bits
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem card_le_decode {Y M : Type} [Fintype M] (s : Finset Y) (decode : M → Y)
    (cover : ∀ y ∈ s, ∃ m, decode m = y) : s.card ≤ Fintype.card M := by
  have sub : s ⊆ Finset.univ.image decode := by
    intro y hy
    obtain ⟨m, hm⟩ := cover y hy
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans_eq Finset.card_univ)

variable {H R₀ I : Type} {A : I → Type} {S : ℕ}

/-- One actual encoder and decoder for all histories and all indices.
The encoder need not be constant on histories with equal answers. -/
def Protocol (R : H → R₀) (C : H → Bits S) (f : (i : I) → H → A i)
    (b : I → ℕ) : Prop :=
  ∃ (encode : (i : I) → H → Bits (b i))
    (decode : (i : I) → R₀ → Bits S → Bits (b i) → A i),
    ∀ i h, decode i (R h) (C h) (encode i h) = f i h

variable [Fintype H]

/-- Distinct answers for one fixed old state, cache word and public query. -/
def answers (R : H → R₀) (C : H → Bits S) (f : (i : I) → H → A i)
    (r : R₀) (c : Bits S) (i : I) : Finset (A i) :=
  (Finset.univ.filter fun h => R h = r ∧ C h = c).image (f i)

/-- All answer tuples attained in the old-state fibre, preserving correlations. -/
def joint (R : H → R₀) (f : (i : I) → H → A i) (r : R₀) : Finset ((i : I) → A i) :=
  (Finset.univ.filter fun h => R h = r).image fun h i => f i h

theorem mem_answers (R : H → R₀) (C : H → Bits S) (f : (i : I) → H → A i)
    (i : I) (h : H) : f i h ∈ answers R C f (R h) (C h) i :=
  Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩

theorem mem_joint (R : H → R₀) (f : (i : I) → H → A i) (h : H) :
    (fun i => f i h) ∈ joint R f (R h) :=
  Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

variable {R : H → R₀} {C : H → Bits S} {f : (i : I) → H → A i} {b : I → ℕ}

theorem joint_witness {r : R₀} {y : (i : I) → A i} (hy : y ∈ joint R f r) :
    ∃ h, R h = r ∧ (fun i => f i h) = y := by
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨h, (Finset.mem_filter.mp hh).2, rfl⟩

theorem answer_bound (p : Protocol R C f b) (r : R₀) (c : Bits S) (i : I) :
    (answers R C f r c i).card ≤ 2 ^ b i := by
  obtain ⟨enc, dec, ok⟩ := p
  rw [← card_bits]
  apply card_le_decode _ (dec i r c)
  intro y hy
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_, rfl, rfl⟩ := Finset.mem_filter.mp hh
  exact ⟨enc i h, ok i h⟩

/-- The per-fibre cardinality bound is exact once C is fixed.
A separate answer codebook is allowed for each public (r,c,i). -/
theorem protocol_iff [∀ i, Nonempty (A i)] :
    Protocol R C f b ↔ ∀ r c i, (answers R C f r c i).card ≤ 2 ^ b i := by
  refine ⟨answer_bound, ?_⟩
  intro bound
  have codes : ∀ r c i, Nonempty (↥(answers R C f r c i) ↪ Bits (b i)) := by
    intro r c i
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, card_bits]
    exact bound r c i
  let code := fun r c i => Classical.choice (codes r c i)
  refine ⟨fun i h => code (R h) (C h) i ⟨f i h, mem_answers R C f i h⟩,
    fun i r c => Function.extend (code r c i) Subtype.val
      (fun _ => Classical.arbitrary (A i)), ?_⟩
  intro i h
  exact (code (R h) (C h) i).injective.extend_apply Subtype.val _
    ⟨f i h, mem_answers R C f i h⟩

/-- A cover uses at most 2^S boxes, one per cache word. Each side has
its own limit. Boxes can overlap and may contain unrealizable tuples. -/
def BoxCover (ys : Finset ((i : I) → A i)) (S : ℕ) (b : I → ℕ) : Prop :=
  ∃ sides : Bits S → (i : I) → Finset (A i),
    (∀ c i, (sides c i).card ≤ 2 ^ b i) ∧ ∀ y ∈ ys, ∃ c, ∀ i, y i ∈ sides c i

/-- Quantifying over arbitrary common caches gives the exact cover
criterion. The cache chosen from a cover depends only on R and the
joint answers, and is selected before the public query is known. -/
theorem cache_iff_cover [∀ i, Nonempty (A i)] :
    (∃ C : H → Bits S, Protocol R C f b) ↔ ∀ r, BoxCover (joint R f r) S b := by
  constructor
  · rintro ⟨C, p⟩ r
    refine ⟨answers R C f r, answer_bound p r, ?_⟩
    intro y hy
    obtain ⟨h, rfl, rfl⟩ := joint_witness hy
    exact ⟨C h, fun i => mem_answers R C f i h⟩
  · intro cov
    unfold BoxCover at cov
    choose sides spec using cov
    let C := fun h => Classical.choose ((spec (R h)).2 _ (mem_joint R f h))
    refine ⟨C, protocol_iff.mpr ?_⟩
    intro r c i
    apply le_trans _ ((spec r).1 c i)
    apply Finset.card_le_card
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, rfl, rfl⟩ := Finset.mem_filter.mp hh
    exact Classical.choose_spec ((spec (R h)).2 _ (mem_joint R f h)) i

/-- Charge storage once and one hypothetical message per member of J.
No simultaneous transmission or sequential interaction is assumed. -/
theorem joint_bound (p : Protocol R C f b) (r : R₀) (J : Finset I) :
    (joint R (fun j : ↥J => f j.val) r).card ≤ 2 ^ (S + ∑ i ∈ J, b i) := by
  obtain ⟨enc, dec, ok⟩ := p
  let M := Bits S × ((j : ↥J) → Bits (b j.val))
  have size : Fintype.card M = 2 ^ (S + ∑ i ∈ J, b i) := by
    dsimp only [M]
    rw [Fintype.card_prod, card_bits, Fintype.card_pi, pow_add]
    simp only [card_bits]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]
  rw [← size]
  apply card_le_decode _ (fun m : M => fun j : ↥J => dec j.val r m.1 (m.2 j))
  intro y hy
  obtain ⟨h, rfl, rfl⟩ := joint_witness hy
  exact ⟨(C h, fun j => enc j.val h), funext fun j => ok j.val h⟩

theorem joint_bits (p : Protocol R C f b) (r : R₀) (J : Finset I) :
    Nat.clog 2 (joint R (fun j : ↥J => f j.val) r).card ≤ S + ∑ i ∈ J, b i :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (joint_bound p r J)

section StaticReads

variable {L : I → Type} {read : (i : I) → H → L i}

/-- For each i, read i h is the complete tuple of values on its
prescribed pages. The read schedule is fixed as part of the model.
The online encoder receives only i, the shared old state and cache,
and this tuple. The decoder never receives the tuple. -/
def ReadProtocol (R : H → R₀) (C : H → Bits S) (f : (i : I) → H → A i)
    (b : I → ℕ) (read : (i : I) → H → L i) : Prop :=
  ∃ (encode : (i : I) → R₀ → Bits S → L i → Bits (b i))
    (decode : (i : I) → R₀ → Bits S → Bits (b i) → A i),
    ∀ i h, decode i (R h) (C h) (encode i (R h) (C h) (read i h)) = f i h

def ReadDetermines (R : H → R₀) (C : H → Bits S) (f : (i : I) → H → A i)
    (read : (i : I) → H → L i) : Prop :=
  ∀ i h k, R h = R k → C h = C k → read i h = read i k → f i h = f i k

omit [Fintype H] in
theorem read_forget (p : ReadProtocol R C f b read) : Protocol R C f b := by
  obtain ⟨enc, dec, ok⟩ := p
  exact ⟨fun i h => enc i (R h) (C h) (read i h), dec, ok⟩

/-- Static reads add precisely a determinacy condition to the count
bound. For sufficiency one can encode a representative of the visible
tuple. No representative is needed for impossible observations. -/
theorem read_protocol_iff [∀ i, Nonempty (A i)] :
    ReadProtocol R C f b read ↔
      (∀ r c i, (answers R C f r c i).card ≤ 2 ^ b i) ∧ ReadDetermines R C f read := by
  constructor
  · intro p
    refine ⟨answer_bound (read_forget p), ?_⟩
    obtain ⟨enc, dec, ok⟩ := p
    intro i h k hr hc hv
    rw [← ok i h, ← ok i k, hr, hc, hv]
  · rintro ⟨bound, det⟩
    obtain ⟨enc, dec, ok⟩ := protocol_iff.mpr bound
    let compatible := fun (i : I) (r : R₀) (c : Bits S) (v : L i) (k : H) =>
      R k = r ∧ C k = c ∧ read i k = v
    refine ⟨fun i r c v =>
      if ex : ∃ k, compatible i r c v k then enc i (Classical.choose ex) else fun _ => false,
      dec, ?_⟩
    intro i h
    have ex : ∃ k, compatible i (R h) (C h) (read i h) k := ⟨h, rfl, rfl, rfl⟩
    simp only [dif_pos ex]
    obtain ⟨hr, hc, hv⟩ := Classical.choose_spec ex
    have correct := ok i (Classical.choose ex)
    rw [hr, hc] at correct
    exact correct.trans (det i _ h hr hc hv)

/-- For a fixed old state there are at most 2^S groups, possibly empty
or overlapping. In each group a query must have few enough distinct
answers, and those answers must be determined by the prescribed reads.
The groups contain histories, since joint answers alone need not specify
what the encoder can observe. -/
def ReadCover (R : H → R₀) (f : (i : I) → H → A i) (S : ℕ) (b : I → ℕ)
    (read : (i : I) → H → L i) (r : R₀) : Prop :=
  ∃ groups : Bits S → Finset H,
    (∀ c, (∀ h ∈ groups c, R h = r) ∧
      (∀ i, ((groups c).image (f i)).card ≤ 2 ^ b i) ∧
      (∀ i, ∀ h ∈ groups c, ∀ k ∈ groups c, read i h = read i k → f i h = f i k)) ∧
    (∀ h, R h = r → ∃ c, h ∈ groups c)

/-- A single cache can support all prescribed reads and widths exactly
when every old-state fibre has a simultaneous feasible group cover. -/
theorem read_cache_iff_cover [∀ i, Nonempty (A i)] :
    (∃ C : H → Bits S, ReadProtocol R C f b read) ↔ ∀ r, ReadCover R f S b read r := by
  constructor
  · rintro ⟨C, p⟩ r
    obtain ⟨bound, det⟩ := read_protocol_iff.mp p
    refine ⟨fun c => Finset.univ.filter fun h => R h = r ∧ C h = c, ?_, ?_⟩
    · intro c
      refine ⟨fun _ hh => (Finset.mem_filter.mp hh).2.1, bound r c, ?_⟩
      intro i h hh k hk eq
      obtain ⟨_, hr, hc⟩ := Finset.mem_filter.mp hh
      obtain ⟨_, kr, kc⟩ := Finset.mem_filter.mp hk
      exact det i h k (hr.trans kr.symm) (hc.trans kc.symm) eq
    · intro h hr
      exact ⟨C h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, rfl⟩⟩
  · intro p
    unfold ReadCover at p
    choose groups good cover using p
    let C := fun h => Classical.choose (cover (R h) h rfl)
    have mem (h : H) : h ∈ groups (R h) (C h) := Classical.choose_spec (cover (R h) h rfl)
    refine ⟨C, read_protocol_iff.mpr ⟨?_, ?_⟩⟩
    · intro r c i
      apply le_trans _ ((good r c).2.1 i)
      apply Finset.card_le_card
      intro y hy
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_, rfl, rfl⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_image.mpr ⟨h, mem h, rfl⟩
    · intro i h k hr hc hv
      have hk : k ∈ groups (R h) (C h) := by
        rw [hr, hc]
        exact mem k
      exact (good (R h) (C h)).2.2 i h (mem h) k hk hv

end StaticReads

section Counterexample

/- Four histories produce the joint answers (0,0), (1,0), (1,1), (1,2).
The first answer needs to be recovered without communication. This
forces the three histories beginning with 1 into a single cache word,
where a single further bit cannot distinguish three second answers. -/

def sampleOld (_ : Option (Fin 3)) : Unit := ()

def sample (i : Bool) (h : Option (Fin 3)) : Fin 3 :=
  if i then h.getD 0 else if h.isSome then 1 else 0

def width (i : Bool) : ℕ := if i then 1 else 0

theorem sample_meets_bounds (r : Unit) (J : Finset Bool) :
    (joint sampleOld (fun j : ↥J => sample j.val) r).card ≤ 2 ^ (1 + ∑ i ∈ J, width i) := by
  by_cases ht : true ∈ J
  · apply le_trans (card_le_decode _
      (fun h : Option (Fin 3) => fun j : ↥J => sample j.val h) ?_)
    · rw [Fintype.card_option, Fintype.card_fin]
      change 2 ^ (1 + 1) ≤ _
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [← Finset.add_sum_erase J width ht]
      exact Nat.add_le_add_left (Nat.le_add_right 1 _) 1
    · intro y hy
      obtain ⟨h, _, rfl⟩ := joint_witness hy
      exact ⟨h, rfl⟩
  · apply le_trans (card_le_decode _
      (fun x : Bool => fun _ : ↥J => if x then (1 : Fin 3) else 0) ?_)
    · rw [Fintype.card_bool]
      change 2 ^ 1 ≤ _
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    · intro y hy
      obtain ⟨h, _, rfl⟩ := joint_witness hy
      refine ⟨h.isSome, ?_⟩
      funext j
      have hf : j.val = false := Bool.eq_false_iff.mpr fun e => ht (e ▸ j.property)
      simp only [hf, sample, Bool.false_eq_true, if_false]

theorem sample_no_cache : ¬ ∃ C : Option (Fin 3) → Bits 1, Protocol sampleOld C sample width := by
  rintro ⟨C, enc, dec, ok⟩
  have diff (i : Fin 3) : C (some i) 0 ≠ C none 0 := by
    intro eq
    have ce : C (some i) = C none := by
      funext j
      rw [Subsingleton.elim j 0]
      exact eq
    have em : enc false (some i) = enc false none := by
      funext j
      exact Fin.elim0 j
    have he : sample false (some i) = sample false none := by
      rw [← ok, ← ok, ce, em]
    exact (by decide : (1 : Fin 3) ≠ 0) he
  have inj : Function.Injective (fun i => enc true (some i)) := by
    intro i j eq
    have ce : C (some i) = C (some j) := by
      funext k
      rw [Subsingleton.elim k 0, Bool.eq_not_of_ne (diff i), Bool.eq_not_of_ne (diff j)]
    change sample true (some i) = sample true (some j)
    change enc true (some i) = enc true (some j) at eq
    rw [← ok, ← ok, ce, eq]
  have hc := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin, card_bits] at hc
  exact (by decide : ¬3 ≤ 2 ^ width true) hc

end Counterexample

end E82.Fibres

#print axioms E82.Fibres.card_bits
#print axioms E82.Fibres.card_le_decode
#print axioms E82.Fibres.mem_answers
#print axioms E82.Fibres.mem_joint
#print axioms E82.Fibres.joint_witness
#print axioms E82.Fibres.answer_bound
#print axioms E82.Fibres.protocol_iff
#print axioms E82.Fibres.cache_iff_cover
#print axioms E82.Fibres.joint_bound
#print axioms E82.Fibres.joint_bits
#print axioms E82.Fibres.read_forget
#print axioms E82.Fibres.read_protocol_iff
#print axioms E82.Fibres.read_cache_iff_cover
#print axioms E82.Fibres.sample_meets_bounds
#print axioms E82.Fibres.sample_no_cache
