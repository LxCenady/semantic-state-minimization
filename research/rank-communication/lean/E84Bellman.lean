import E84Plan
import E84Codec
open Finset
namespace E84.Plan
variable {P T : Finset ℕ} {c price : ℕ → ℕ → ℕ} {raw : Bool} {B n : ℕ}

/-- Reaching every permitted cut is guaranteed when all requested cuts
are themselves permitted, by taking consecutive edges if necessary. -/
lemma reachable (price : ℕ → ℕ → ℕ) (B : ℕ) (raw : Bool) (h0 : 0∈P)
    (ht : T⊆P) (j : ℕ) (hj : j∈P) : ∃ v, Paid P (cost T raw) price B j v := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j=0
    · rw [hz];exact ⟨0,.zero h0⟩
    let A := P.filter (fun i => i<j)
    have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨h0,Nat.pos_of_ne_zero hz⟩⟩
    let i := A.max' ha
    obtain ⟨hi,he⟩ := mem_filter.mp (show i ∈ A from max'_mem _ _)
    obtain ⟨v,hv⟩ := ih i he hi
    refine ⟨_,.add hv hj he ?_⟩
    rw [cost_zero _ _ (fun t h u => (not_le.mpr u.1)
      (le_max' A t (mem_filter.mpr ⟨ht h,u.2⟩)))]
    omega

theorem certificate (price : ℕ → ℕ → ℕ) (B : ℕ) (raw : Bool)
    (h0 : 0∈P) (ht : T⊆P) : ∃ D, Dist P (cost T raw) price B D := by
  classical
  have he : ∀ j, ∃ v, j∈P → Paid P (cost T raw) price B j v ∧
      ∀ w,Paid P (cost T raw) price B j w → v≤w := by
    intro j
    by_cases h : j∈P
    · have hz := reachable price B raw h0 ht j h
      exact ⟨Nat.find hz,fun _ => ⟨Nat.find_spec hz,fun _ hu => Nat.find_min' hz hu⟩⟩
    · exact ⟨0,fun hu => (h hu).elim⟩
  choose D hD using he
  have hz : D 0=0 := Nat.eq_zero_of_le_zero ((hD 0 h0).2 0 (.zero h0))
  have htr : ∀ i ∈ P,∀ j ∈ P,i<j → cost T raw i j≤B → D j≤D i+price i j :=
    fun i hi j hj h v => (hD _ hj).2 _ (.add (hD _ hi).1 hj h v)
  refine ⟨D,hz,h0,htr,?_⟩
  intro j hj hp
  have hu : ∀ v,Paid P (cost T raw) price B j v →
      ∃ i ∈ P,i<j ∧ cost T raw i j≤B ∧ D i+price i j≤v := by
    intro v h
    cases h with
    | zero => omega
    | @add i j v h hi hl hb =>
      have he : i∈P := by cases h <;> assumption
      exact ⟨i,he,hl,hb,Nat.add_le_add_right ((hD _ he).2 _ h) _⟩
  obtain ⟨i,hi,hl,hb,he⟩ := hu _ (hD _ hj).1
  exact ⟨i,hi,hl,hb,le_antisymm (htr i hi _ hj hl hb) he⟩

theorem price_exact (h0 : 0∈P) (ht : T⊆P) (hn : n∈P) (B : ℕ) :
    ∃ D, Dist P (cost T false) (reserve n) B D ∧
      ∀ b,(∃ v≤b,Paid P (cost T false) (reserve n) B n v) ↔ D n≤b := by
  obtain ⟨D,hD⟩ := certificate (reserve n) B false h0 ht
  exact ⟨D,hD,reservation_iff hD hn⟩

open Arith in
theorem reserve_pay {a b p d r v : ℕ} {xs : List Bool} (hb : b<n)
    (hn : n≤limit) (h : Run (n-a) (b-a) 0 (4*Q) xs r v) (ht : Tally r p d) :
    8+(finish (n-a) (b-a) p d+7)/8 ≤ reserve n a b := by
  have hs := terminated (show n-a≤limit by omega) h ht
  rw [reserve,if_neg hb.ne]
  omega

end E84.Plan
