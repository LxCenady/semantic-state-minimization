import PropTenSnapshot
import GatedExact

/-! Integer reciprocal decay. The full-overwrite specialization of
Theorem 9 uses only digit pairs belonging to the snapshot grid. -/
namespace SSM.Slice.Rate
noncomputable section
open scoped Classical
open SSM.Async SSM.Gated
variable (r : Rate) {δ : ℝ}

theorem same_value (p : Params) (write : p.β = 1) (decay : p.α = r.a)
    (w : Word) (i : Fin 2) : p.value w i = r.value w i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j,v⟩ := a
    simp [Params.value,value,ih,Params.γ,write,decay]

theorem grid_le (pos : 0 < δ) (p : Params) (width : p.Δ = δ) (decay : p.α = r.a) :
    Fintype.card (p.Memory 2) ≤ r.snap δ := by
  have small (i : ℕ) (h : i ≤ p.m) : (i:ℝ)*δ < 1 := by
    rw [← width]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) p.delta_pos.le).trans_lt p.m_spec.1
  have mem (z : p.Memory 2) : (z.val 0,z.val 1) ∈ r.cells δ := by
    have bound (i : Fin 2) := (below_bins pos).mpr (small _ (z.property.bound i))
    refine (r.mem_cells pos).mpr ⟨bound _,bound _,?_⟩
    let j := order z.val 1
    have hj : p.b * z.val j ≤ p.m := by simpa [j] using z.property (1:Fin 2)
    have e := small _ hj
    rw [Nat.cast_mul] at e
    have h : z.val j < bins δ r.a := by
      rw [below_bins pos,← decay,Params.α]
      exact (lt_div_iff₀ p.base_pos).mpr (by linarith)
    have two : j = 0 ∨ j = 1 := by omega
    rcases two with eq|eq <;> rw [eq] at h
    · exact Or.inl h
    · exact Or.inr h
  rw [← r.cells_card pos,← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun z : p.Memory 2 => (⟨_,mem z⟩ : r.cells δ)) ?_
  intro z y e
  have eq : (z.val 0,z.val 1) = (y.val 0,y.val 1) := congrArg Subtype.val e
  apply Subtype.ext
  funext i
  fin_cases i
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

theorem reciprocal (pos : 0 < δ) {b : ℕ} (eq : 1/r.a = b) :
    r.online δ = r.snap δ := by
  have hb : 2 ≤ b := by
    have gt : (1:ℝ) < b := by
      rw [← eq]
      exact (lt_div_iff₀ r.pos).mpr (by simpa using r.small)
    exact_mod_cast gt
  let p : Params := ⟨b,1,δ/2,hb,one_pos,le_rfl,half_pos pos⟩
  have width : p.Δ = δ := by simp [p,Params.Δ]; ring
  have decay : p.α = r.a := by simp [p,Params.α,← eq]
  have ok : r.Accurate δ (p.quantizer 2) := by
    intro w hw i
    have h := p.accurate (Set.Icc 0 1) Set.Subset.rfl (d:=2) w hw i
    rw [r.same_value p rfl decay] at h
    exact h
  exact le_antisymm ((r.online_le_card _ ok).trans (r.grid_le pos p width decay))
    (r.snap_le_online pos)

end
end SSM.Slice.Rate
#print axioms SSM.Slice.Rate.reciprocal
