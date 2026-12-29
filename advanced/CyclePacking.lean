import CyclePackingWords
import ExposedLoops
import VectorDefect

/-! Cycle directions of the two-scale lower bound. K periods per side
suffice for padding, including the case K=1. The constant may depend on
the chosen cycle and its access, connector and return paths. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.CycleDefect SSM.VectorDefect
variable {Q A J : Type} {dim : ℕ}

theorem pair_run (step : Q → A → Q) (p : Q × Q) (s : List A) :
    run (pairStep step) p s = (run step p.1 s,run step p.2 s) := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => exact ih (pairStep step p a)

theorem run_copies (step : Q → A → Q) {p : Q} {s : List A}
    (cl : run step p s = p) (i : ℕ) : run step p (copies s i) = p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [copies,run_append,cl,ih]

theorem total_copies (d : System Q A J) {p : Q} {s : List A}
    (cl : run d.step p s = p) (i : ℕ) (j : J) :
    d.total p (copies s i) j = i*d.total p s j := by
  induction i with
  | zero => change 0 = _; simp
  | succ i ih => rw [copies,total_append,cl,ih]; push_cast; ring

theorem total_path (d : System Q A (Fin dim)) (p : Q) (s : List A) (j : Fin dim) :
    path d.step d.weight p s j = (d.total p s j:ℚ) := by
  induction s generalizing p with
  | nil => simp [path,total,score]
  | cons a s ih =>
    change path _ _ _ _ _ = ((d.weight p a j + d.total (d.step p a) s j:ℤ):ℚ)
    rw [Int.cast_add,path,Pi.add_apply,ih]
    rfl

theorem cycle_pack (d : System Q A (Fin dim)) (p : Q × Q) (s : List A)
    (cl : run (pairStep d.step) p s = p) :
    ∃ C : ℕ, ∀ (K m : ℕ), 0 < K → ∃ x : Fin (m+1) → d.Loop,
      (∀ i, (x i).word.length ≤ C*(K+m)) ∧
      (∀ i j, Match K (x i).word (x j).word) ∧
      ∀ i, path d.step d.weight d.o (x i).word =
        path d.step d.weight d.o (x 0).word + (i.val:ℚ) •
          (path d.step d.weight p.1 s - path d.step d.weight p.2 s) := by
  rw [pair_run] at cl
  have cp : run d.step p.1 s = p.1 := congrArg Prod.fst cl
  have cq : run d.step p.2 s = p.2 := congrArg Prod.snd cl
  obtain ⟨u,hu⟩ := d.connected d.o p.1
  obtain ⟨c,hc⟩ := d.connected p.1 p.2
  obtain ⟨v,hv⟩ := d.connected p.2 d.o
  refine ⟨u.length+c.length+v.length+2*s.length,?_⟩
  intro K m pos
  let x (i : Fin (m+1)) : d.Loop :=
    ⟨u ++ split_run s c K m i.val ++ v,by
      simp only [split_run,padded,run_append,hu,run_copies _ cp,run_copies _ cq,hc,hv]⟩
  refine ⟨x,?_,?_,?_⟩
  · intro i
    have h := Nat.le_of_lt_succ i.isLt
    have aux := Nat.le_mul_of_pos_right (u.length+c.length+v.length) (show 0 < K+m by omega)
    simp only [x,split_run,padded,List.length_append,copies_len, Nat.sub_mul]
    have le := Nat.mul_le_mul_right s.length h
    nlinarith [Nat.sub_add_cancel le]
  · intro i j
    have h := (split_match s c K m i.val (Nat.le_of_lt_succ i.isLt)).trans
      (split_match s c K m j.val (Nat.le_of_lt_succ j.isLt)).symm
    exact (h.append_left u).append_right v
  · intro i
    funext a
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,total_path,x,split_run,
      padded,total_append,run_append,hu,hc,run_copies _ cp,run_copies _ cq,
      total_copies _ cp,total_copies _ cq,Fin.val_zero,Nat.sub_zero]
    push_cast [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.cycle_pack
