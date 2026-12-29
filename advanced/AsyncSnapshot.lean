import AsyncExact
import PropTenSnapshot

/-! The one-address snapshot comparison following Theorem 8.
Reachable values use finite legal writes from zero. -/
namespace SSM.Async.Cell
open SSM.Slice
noncomputable section
open scoped Classical
variable (p : Cell)

abbrev Word := List (Unit × ℝ)

def exact (w : Word) := truth (fun _ => p) w ()

def attainable : Set ℝ := {x | ∃ w, Legal (full Unit) w ∧ p.exact w = x}

theorem inside_interval (w : Word) (h : Legal (full Unit) w) :
    p.exact w ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact ⟨le_rfl,zero_le_one⟩
  | cons a w ih =>
    obtain ⟨⟨⟩,v⟩ := a
    obtain ⟨hv,hw⟩ := legal_cons.mp h
    obtain ⟨lo,hi⟩ := ih hw
    change v ∈ Set.Icc (0:ℝ) 1 at hv
    rw [Cell.exact,truth,if_pos rfl,write]
    unfold Cell.exact at lo hi
    have c := sub_nonneg.mpr p.contract
    exact ⟨add_nonneg (mul_nonneg c lo) (mul_nonneg p.rate.le hv.1),
      by linarith [mul_le_mul_of_nonneg_left hi c,mul_le_mul_of_nonneg_left hv.2 p.rate.le]⟩

theorem repeated (v : ℝ) (n : ℕ) :
    p.exact (List.replicate n ((),v)) = (1-(1-p.η)^n)*v := by
  induction n with
  | zero => simp [exact,truth]
  | succ n ih =>
    rw [List.replicate_succ]
    unfold Cell.exact at *
    rw [truth,if_pos rfl,write,ih,pow_succ]
    ring

theorem reaches_below_one {x : ℝ} (h : x ∈ Set.Ico (0:ℝ) 1) :
    x ∈ p.attainable := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h.2)
    (sub_lt_self (1:ℝ) p.rate)
  have hi : x < 1-(1-p.η)^n := by linarith
  have q := h.1.trans_lt hi
  let v := x/(1-(1-p.η)^n)
  have legal : v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.1 q.le,(div_le_one q).mpr hi.le⟩
  refine ⟨List.replicate n ((),v),?_,?_⟩
  · intro a ha
    rw [List.eq_of_mem_replicate ha]
    exact legal
  · rw [repeated]
    exact mul_div_cancel₀ x q.ne'

theorem dense : closure p.attainable = Set.Icc (0:ℝ) 1 := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro _ ⟨w,hw,rfl⟩
    exact p.inside_interval w hw
  · rw [← closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact closure_mono (fun _ h => p.reaches_below_one h)

def Snapshot (m : ℕ) :=
  ∃ (encode : ℝ → Fin m) (read : Fin m → ℝ),
    ∀ x ∈ p.attainable, |read (encode x) - x| ≤ p.ε

theorem snap_minimum : IsLeast {m | p.Snapshot m} (bins (2*p.ε) 1) := by
  let δ := 2*p.ε
  have pos : 0 < δ := mul_pos two_pos p.pos
  have half : δ/2 = p.ε := by unfold δ; ring
  constructor
  · refine ⟨fun x => ⟨bin δ (min x 1),bin_bound pos one_pos (min_le_right x 1)⟩,
      fun i => (i.val:ℝ)*δ + δ/2,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨lo,hi⟩ := p.inside_interval w hw
    change |(bin δ (min (p.exact w) 1):ℝ)*δ + δ/2 - p.exact w| ≤ _
    rw [min_eq_left hi]
    exact (bin_error pos lo).trans_eq half
  · rintro m ⟨encode,read,ok⟩
    obtain ⟨t,gt,fit⟩ := pitch pos one_pos
    let a := (δ+t)/2
    have h : δ < a := by unfold a; linarith
    have words (i : Fin (bins δ 1)) : (i.val:ℝ)*a ∈ p.attainable := by
      apply p.reaches_below_one
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (pos.trans h).le,?_⟩
      by_cases e : i.val = 0
      · simp [e]
      have lt : a < t := by unfold a; linarith
      exact (mul_lt_mul_of_pos_left lt (by exact_mod_cast Nat.pos_of_ne_zero e :
        (0:ℝ) < i.val)).trans_le (fit _ i.isLt)
    have inj : Function.Injective (fun i : Fin (bins δ 1) => encode (i.val*a)) := by
      intro i j e
      have f := ok _ (words i)
      change encode (i.val*a) = encode (j.val*a) at e
      rw [e] at f
      exact Fin.ext (separated_digits h pos (f.trans_eq half.symm)
        ((ok _ (words j)).trans_eq half.symm))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def Stationary (m : ℕ) :=
  ∃ (S : Type) (c : Code Unit S), c.Correct (full Unit) (fun _ => p) ∧
    (c.reached (full Unit)).Finite ∧ Nat.card (c.reached (full Unit)) = m

theorem online_minimum : IsLeast {m | p.Stationary m} p.count := by
  obtain ⟨ok,size,lb⟩ := interval_optimum (fun _ : Unit => p)
  simp only [Fintype.prod_unique] at size lb
  refine ⟨⟨_,_,ok,Set.toFinite _,size⟩,?_⟩
  rintro _ ⟨S,c,h,f,rfl⟩
  exact lb S c h f

def slowCell : Cell := ⟨1/100,1/1000,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem one_address :
    IsLeast {m | slowCell.Stationary m} 49901 ∧
    IsLeast {m | slowCell.Snapshot m} 500 := by
  have a := slowCell.online_minimum
  have b := slowCell.snap_minimum
  have x : slowCell.count = 49901 := by norm_num [count,steps,slowCell]
  have y : bins (2*slowCell.ε) 1 = 500 := by norm_num [bins,slowCell]
  rw [x] at a
  rw [y] at b
  exact ⟨a,b⟩

end
end SSM.Async.Cell
#print axioms SSM.Async.Cell.dense
#print axioms SSM.Async.Cell.snap_minimum
#print axioms SSM.Async.Cell.online_minimum
#print axioms SSM.Async.Cell.one_address
