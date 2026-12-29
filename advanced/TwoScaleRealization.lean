import TwoScalePrice

/-! Close the integer differences under concatenation and reversal of
the comparison. Saturation then permits rational linear combinations with
one multiplier and one length constant for all matching context depths. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

variable [Nonempty A]

def actual (j : ℕ) : AddSubgroup (ℕ → Charge A d) where
  carrier := {u | ∃ C, ∀ l, SamePast M j = SamePast M l → Aligned M C l (u l)}
  zero_mem' := ⟨0, fun l _ => aligned_zero M l⟩
  add_mem' := by
    rintro u v ⟨C,h⟩ ⟨E,g⟩
    exact ⟨C+E,fun l e => aligned_add M (h l e) (g l e)⟩
  neg_mem' := by
    rintro u ⟨C,h⟩
    exact ⟨C,fun l e => aligned_neg M (h l e)⟩

def attainable (j : ℕ) : Submodule ℚ (ℕ → Charge A d) where
  carrier := {u | ∃ t : ℕ, 0 < t ∧ (t:ℚ) • u ∈ actual M j}
  zero_mem' := ⟨1,by decide,by rw [smul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro u v ⟨t,ht,a⟩ ⟨s,hs,b⟩
    refine ⟨t*s,Nat.mul_pos ht hs,?_⟩
    rw [Nat.cast_mul,smul_add,mul_comm,mul_smul,mul_comm (s:ℚ),
      mul_smul,Nat.cast_smul_eq_nsmul ℚ s,Nat.cast_smul_eq_nsmul ℚ t ((s:ℚ) • v)]
    exact (actual M j).add_mem ((actual M j).nsmul_mem a s) ((actual M j).nsmul_mem b t)
  smul_mem' := by
    rintro q u ⟨t,ht,a⟩
    refine ⟨q.den*t,Nat.mul_pos q.den_pos ht,?_⟩
    rw [Nat.cast_mul,← mul_smul,mul_right_comm,Rat.den_mul_eq_num,mul_smul,
      Int.cast_smul_eq_zsmul]
    exact (actual M j).zsmul_mem a q.num

theorem actual_le {j : ℕ} {u : ℕ → Charge A d} (a : u ∈ actual M j) :
    u ∈ attainable M j := ⟨1,by decide,by simpa using a⟩

def link (p t : Q) := (M.connected p t).choose

omit [Nonempty A] in
theorem link_ok (p t : Q) : run M.step p (link M p t) = t :=
  (M.connected p t).choose_spec

def loopOf (l : ℕ) (x : List A) (h : Closed M l x) : M.Loop where
  word := (pad A l ++ x) ++ link M (root M l) M.o
  closed := by
    rw [run_append,run_append]
    exact (congrArg (fun p => run M.step p _) h.1).trans (link_ok M _ _)

theorem realize_loop {l C : ℕ} {v : Vec d} (h : Aligned M C l (v,0)) :
    ∃ x y : M.Loop, x.word.length ≤ (C+1)*(l+1) + (link M (root M l) M.o).length ∧
      Match (l+1) x.word y.word ∧ val M M.o x.word - val M M.o y.word = v := by
  obtain ⟨x,y,hx,hy,len,e⟩ := h
  have eq := congrArg Prod.snd e
  simp only [price,Prod.snd_sub,sub_eq_zero,sub_left_inj] at eq
  refine ⟨loopOf M l x hx,loopOf M l y hy,?_,?_,?_⟩
  · simp only [loopOf,List.length_append,pad_len,add_mul,one_mul]
    omega
  · apply Match.append_right
    exact signal_match eq (hx.2.trans hy.2.symm)
      (by rw [List.take_append_of_le_length (pad_len A l).ge,
        List.take_append_of_le_length (pad_len A l).ge])
  · simp only [loopOf,val_append,run_append,← show root M l = run M.step M.o (pad A l) from rfl,hx.1,hy.1,
      add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
    exact congrArg Prod.fst e

theorem to_slow [Fintype Q] {j : ℕ} {v : Vec d}
    (mem : (fun _ => (v,0)) ∈ attainable M j) : Slow M j v := by
  obtain ⟨T,hT,C,works⟩ := mem
  obtain ⟨B,bound⟩ := Finite.exists_le (fun p => (link M p M.o).length)
  refine ⟨C+1+B,T,hT,?_⟩
  intro l e
  have a : Aligned M C l ((T:ℚ) • v,0) := by
    simpa only [Pi.smul_apply,Prod.smul_mk,smul_zero] using works l e
  obtain ⟨x,y,len,matchxy,eq⟩ := realize_loop M a
  refine ⟨x,y,len.trans ?_,matchxy,eq⟩
  rw [add_mul (C+1)]
  exact Nat.add_le_add (le_refl _) ((bound (root M l)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))


end
end SSM.TwoScale

#print axioms SSM.TwoScale.to_slow
