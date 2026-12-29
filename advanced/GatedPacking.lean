import GatedModel

/-! A packing by length-d histories on the equally spaced drive grid.
Each address appears exactly once, even when its digit is zero. -/
namespace SSM.Gated.Params
noncomputable section
open scoped Classical
open SSM.Async

variable (p : Params) {d : ℕ}

theorem absent (w : List (Fin d × ℝ)) (i : Fin d) (h : ∀ a ∈ w, i ≠ a.1) :
    p.value w i = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j,v⟩ := a
    have e : i ≠ j := h _ List.mem_cons_self
    rw [value,if_neg e,ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),mul_zero]

/-- With distinct keys, a write listed at position j has had exactly
j unselected decays. Its own predecessor value is zero. -/
theorem address_read {n : ℕ} (key : Fin n → Fin d) (inj : Function.Injective key)
    (v : Fin n → ℝ) (j : Fin n) :
    p.value (List.ofFn fun i => (key i,v i)) (key j) = p.α^j.val * (p.β*v j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ,value]
    refine Fin.cases ?_ (fun k => ?_) j
    · have e : p.value (List.ofFn fun i : Fin n => (key i.succ,v i.succ)) (key 0) = 0 := by
        apply p.absent
        intro a ha
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        exact fun h => (Fin.succ_ne_zero i) (inj h).symm
      simp [e]
    · have ne : key k.succ ≠ key 0 := fun h => Fin.succ_ne_zero k (inj h)
      have f := ih (fun i => key i.succ)
        (fun _ _ h => Fin.succ_injective _ (inj h)) (fun i => v i.succ) k
      rw [if_neg ne,f,Fin.val_succ,pow_succ]
      ring

def drive (z : p.Memory d) (j : Fin d) :=
  ((p.b^j.val * z.val (order z.val j) : ℕ) : ℝ) / p.m

def witness (z : p.Memory d) :=
  List.ofFn fun j => (order z.val j,p.drive z j)

theorem witness_length (z : p.Memory d) : (p.witness z).length = d := List.length_ofFn

theorem witness_legal (A : Set ℝ) (incl : (p.levels : Set ℝ) ⊆ A) (z : p.Memory d) :
    Legal (fun _ => A) (p.witness z) := by
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact incl (p.mem_levels (z.property j))

theorem witness_value (z : p.Memory d) (i : Fin d) :
    p.value (p.witness z) i = p.β * z.val i / p.m := by
  obtain ⟨j,rfl⟩ := (order z.val).surjective i
  rw [witness,p.address_read _ (order z.val).injective,drive,Nat.cast_mul,Nat.cast_pow]
  have cancel : p.α ^ j.val * (p.b:ℝ) ^ j.val = 1 := by
    rw [← mul_pow,α,div_mul_cancel₀ _ p.base_pos.ne',one_pow]
  calc
    _ = (p.α ^ j.val * (p.b:ℝ) ^ j.val) * (p.β * z.val (order z.val j) / p.m) := by ring
    _ = _ := by rw [cancel,one_mul]

theorem gap (strong : (p.m:ℝ)*p.Δ < p.β) {x y : ℕ} (bound : y ≤ p.m) (lt : x < y) :
    p.Δ < p.β*y/p.m - p.β*x/p.m := by
  have pos : (0:ℝ) < p.m := by exact_mod_cast (Nat.zero_lt_of_lt (lt.trans_le bound))
  have le : (x:ℝ) + 1 ≤ y := by exact_mod_cast lt
  rw [← sub_div]
  exact (lt_div_iff₀ pos).mpr (by linarith [mul_le_mul_of_nonneg_left le p.strength.le])

/-- Applies to arbitrary labels, even with a free clock at readout. -/
theorem separates {S : Type} (strong : (p.m:ℝ)*p.Δ < p.β)
    (label : p.Memory d → S) (read : S → ℕ → Fin d → ℝ)
    (ok : ∀ z i, |read (label z) (p.witness z).length i -
      p.value (p.witness z) i| ≤ p.ε) :
    Function.Injective label := by
  have le {z w : p.Memory d} (e : label z = label w) (i : Fin d) : z.val i ≤ w.val i := by
    by_contra! ht
    have gap := p.gap strong (z.property.bound i) ht
    have a := ok z i
    have b := ok w i
    rw [witness_length,witness_value,e,abs_le] at a
    rw [witness_length,witness_value,abs_le] at b
    unfold Δ at gap
    linarith
  intro z w e
  exact Subtype.ext (funext fun i => le_antisymm (le e i) (le e.symm i))

theorem snapshot_lower {S : Type} [Fintype S] (strong : (p.m:ℝ)*p.Δ < p.β)
    (encode : List (Fin d × ℝ) → S) (read : S → ℕ → Fin d → ℝ)
    (ok : ∀ w, Legal (fun _ => (p.levels : Set ℝ)) w →
      ∀ i, |read (encode w) w.length i - p.value w i| ≤ p.ε) :
    Fintype.card (p.Memory d) ≤ Fintype.card S :=
  Fintype.card_le_of_injective (fun z => encode (p.witness z))
    (p.separates strong _ read fun z => ok _ (p.witness_legal _ Set.Subset.rfl z))

theorem lower {S : Type} (strong : (p.m:ℝ)*p.Δ < p.β)
    (A : Set ℝ) (incl : (p.levels : Set ℝ) ⊆ A)
    (c : Code (Fin d) S) (ok : p.Correct A c)
    (fin : (c.reached (fun _ => A)).Finite) :
    Fintype.card (p.Memory d) ≤ Nat.card (c.reached (fun _ => A)) := by
  letI := fin.fintype
  rw [Nat.card_eq_fintype_card]
  let label (z : p.Memory d) : c.reached (fun _ => A) :=
    ⟨c.run (p.witness z),_,p.witness_legal A incl z,rfl⟩
  exact Fintype.card_le_of_injective label (p.separates strong label
    (fun s _ => c.read s.val) fun z => ok _ (p.witness_legal A incl z))

end
end SSM.Gated.Params
#print axioms SSM.Gated.Params.snapshot_lower
#print axioms SSM.Gated.Params.lower
