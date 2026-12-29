import CyclePacking

/-! The two rational direction spaces in §3. The ordinary definition of a
cycle here allows a non-simple closed directed walk, including the empty walk. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

abbrev Vec (d : ℕ) := Fin d → ℚ

def pay (p : Q) (a : A) : Vec d := asRat d (M.weight p a)

abbrev val (p : Q) (w : List A) := path M.step M.weight p w

theorem val_append (p : Q) (x y : List A) :
    val M p (x++y) = val M p x + val M (run M.step p x) y := by
  induction x generalizing p with
  | nil => simp [val,path,run]
  | cons a x ih =>
    change pay M p a + val M (M.step p a) (x++y) =
      pay M p a + val M (M.step p a) x + val M (run M.step (M.step p a) x) y
    rw [ih,add_assoc]

theorem connected : Connected M.step := by
  intro p q
  obtain ⟨w,e⟩ := M.connected p q
  exact ⟨w,(run_fold M.step p w).symm.trans e⟩

def SamePast (j : ℕ) (p t : Q) :=
  ∃ (s : List A) (u v : Q), s.length = j ∧ run M.step u s = p ∧ run M.step v s = t

theorem common_le_block {j : ℕ} {p t : Q} (h : SamePast M j p t) :
    Past.Block M.step j p t := by
  obtain ⟨s,u,v,hs,rfl,rfl⟩ := h
  rw [run_fold,run_fold]
  exact .word s hs u v

theorem lift_block {j l : ℕ} (same : SamePast M j = SamePast M l)
    {p t : Q} (h : Past.Block M.step j p t) : Past.Block M.step l p t := by
  induction h with
  | refl p => exact .refl p
  | flip _ ih => exact .flip ih
  | join _ _ ih ih' => exact .join ih ih'
  | word s hs p t =>
    apply common_le_block M
    rw [← same]
    exact ⟨s,p,t,hs,run_fold _ _ _,run_fold _ _ _⟩

def V (z : Q → Vec d) (j : ℕ) : Submodule ℚ (Vec d) :=
  Submodule.span ℚ (Set.range (diff M.step j (corrected M.step (pay M) z)))

theorem V_le (z : Q → Vec d) {j l : ℕ}
    (sub : ∀ p q, Past.Block M.step j p q → Past.Block M.step l p q) :
    V M z j ≤ V M z l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨p,q⟩,h⟩,a⟩,rfl⟩
  exact Submodule.subset_span ⟨(⟨(p,q),sub p q h⟩,a),rfl⟩

theorem V_congr (z : Q → Vec d) {j l : ℕ} (h : SamePast M j = SamePast M l) :
    V M z j = V M z l :=
  le_antisymm (V_le M z fun _ _ => lift_block M h)
    (V_le M z fun _ _ => lift_block M h.symm)

theorem V_cutoff [Fintype Q] (z : Q → Vec d) (K : ℕ) (hk : Fintype.card Q ≤ K) :
    V M z (K-1) = V M z (Fintype.card Q - 1) := by
  have h : Past.Stable M.step (Fintype.card Q - 1) := by
    simpa using Past.cutoff M.step M.o (Finset.univ : Finset Q).toList (by simp)
  have e (p q) : Past.Block M.step (K-1) p q ↔ Past.Block M.step (Fintype.card Q - 1) p q := by
    simpa only [show Fintype.card Q - 1 + (K - 1 - (Fintype.card Q - 1)) = K-1 by omega] using
      Past.plateau M.step h (K-1-(Fintype.card Q-1)) p q
  exact le_antisymm (V_le M z fun _ _ => (e _ _).mp)
    (V_le M z fun _ _ => (e _ _).mpr)

/-- Corrected path differences between two starts stay in the given space.
Applying this to a closed walk removes the potentials at both ends. -/
theorem path_mod (z : Q → Vec d) (j : ℕ) (w : List A) (p t : Q)
    (h : Past.Block M.step j p t) :
    val M p w - val M t w - (z p-z t) +
      (z (run M.step p w)-z (run M.step t w)) ∈ V M z j := by
  induction w generalizing p t with
  | nil => simp [val,path,run]
  | cons a s ih =>
    have e : corrected M.step (pay M) z p a - corrected M.step (pay M) z t a ∈ V M z j :=
      Submodule.subset_span ⟨(⟨(p,t),h⟩,a),rfl⟩
    have e' := ih _ _ (Past.finer M.step (Past.image M.step h a))
    convert Submodule.add_mem _ e e' using 1
    simp only [corrected,pay,run,val,path]
    abel

theorem D_le (z : Q → Vec d) (j : ℕ) : D M.step M.weight ≤ V M z j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨p,t⟩,w,cl,rfl⟩
  cases w with
  | nil => simp [path]
  | cons a s =>
    let w := a::s
    have c : run M.step p w = p ∧ run M.step t w = t := by
      simpa [System.pair_run,w] using cl
    have h : Past.Block M.step j p t := by
      let word := copies w j
      have len : j ≤ word.length := by
        simp only [word,copies_len]
        exact Nat.le_mul_of_pos_right j (by simp [w])
      let u := word.take (word.length-j)
      let v := word.drop (word.length-j)
      have reach (x : Q) (h : run M.step x w = x) :
          run M.step (run M.step x u) v = x := by
        rw [← run_append,show u++v=word from List.take_append_drop _ _]
        exact System.run_copies _ h j
      exact common_le_block M ⟨v,_,_,by simp only [v,List.length_drop]; omega,
        reach _ c.1,reach _ c.2⟩
    have e := path_mod M z j w p t h
    rw [c.1,c.2,sub_add_cancel] at e
    exact e

def h := Module.finrank ℚ (D M.step M.weight)
def r (z : Q → Vec d) (K : ℕ) := Module.finrank ℚ (V M z (K-1))

theorem ranks (z : Q → Vec d) (K : ℕ) : h M ≤ r M z K :=
  Submodule.finrank_mono (D_le M z _)

theorem r_stable [Fintype Q] (z : Q → Vec d) (K : ℕ) (hk : Fintype.card Q ≤ K) :
    r M z K = r M z (Fintype.card Q) := by rw [r,r,V_cutoff M z K hk]


end
end SSM.TwoScale

#print axioms SSM.TwoScale.D_le
#print axioms SSM.TwoScale.ranks
#print axioms SSM.TwoScale.r_stable
