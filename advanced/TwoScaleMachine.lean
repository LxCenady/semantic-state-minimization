import TwoScaleFamilies
import TwoScaleRows
import ExposedTransfer

/-! Two widths, one unconditional update, and an explicit readout contract.
The private state includes the reward automaton. Exact output means the
original integer score vector. Histograms are read only when answering. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

open SSM.Window
variable {u v K N L : ℕ}
variable (a : Fin u → Q → A → ℤ) (b : Fin v → Q → A → ℤ)

abbrev Slots (Q : Type) (u v K N L : ℕ) :=
  Q × (Fin u → Fin (width (L*N) 1)) × (Fin v → Fin (width (L*N) K))

def Blind {S : Type} (c : Machine A S) :=
  ∀ s n m h g a, c.next s n h a = c.next s m g a

def registers (K N L : ℕ) : Machine A (Slots Q u v K N L) where
  initial := (M.o,fun _ => save _ _ 0,fun _ => save _ _ 0)
  next s _ _ x := (M.step s.1 x,fun i => update (s.2.1 i) (a i s.1 x),
    fun i => update (s.2.2 i) (b i s.1 x))

theorem blind (K N L : ℕ) : Blind (registers M a b K N L) :=
  fun _ _ _ _ _ _ => rfl

theorem slots (K N L : ℕ) (x : List A) :
    (registers M a b K N L).state K x =
      (run M.step M.o x,fun i => save (L*N) 1 (stream M (a i) x),
        fun i => save (L*N) K (stream M (b i) x)) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton w s ih =>
    rw [Machine.update,ih]
    simp only [registers,stream,score_append,run_append,run,score,add_zero,update_save]

theorem stream_le (a : Q → A → ℤ) (h : ∀ p s, |a p s| ≤ (L:ℤ)) (x : List A) :
    |stream M a x| ≤ (L:ℤ) * x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [stream,score]
  | append_singleton w s ih =>
    simp only [stream,score_append,score,add_zero,List.length_append,List.length_cons,
      List.length_nil,Int.natCast_add,Int.natCast_one,Int.natCast_zero,mul_add,mul_one,mul_zero,zero_add]
    exact (abs_add_le _ _).trans (add_le_add ih (h _ _))

theorem direct_read (a : Q → A → ℤ) (h : ∀ p s, |a p s| ≤ (L:ℤ)) {x : List A}
    (len : x.length ≤ N) : read (L*N) 1 0 (save (L*N) 1 (stream M a x)) = stream M a x := by
  apply exact_read (by decide)
  simp only [Nat.cast_one,one_mul,sub_zero,Nat.cast_mul]
  exact (stream_le M a h x).trans (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr len) (Int.ofNat_nonneg L))

theorem decode_by_agreement {S : Type} (c : Machine A S)
    (h : ∀ x y : List A, x.length ≤ N → y.length ≤ N →
      c.state K x = c.state K y → hist K x = hist K y → val M M.o x = val M M.o y) :
    ∃ read : S → (List A → ℕ) → Fin d → ℤ, ∀ x : List A, x.length ≤ N →
      read (c.state K x) (hist K x) = M.total M.o x := by
  let P (s : S) (g : List A → ℕ) (x : List A) :=
    x.length ≤ N ∧ c.state K x = s ∧ hist K x = g
  let decode (s : S) (g : List A → ℕ) :=
    if e : ∃ x, P s g x then M.total M.o e.choose else 0
  refine ⟨decode,?_⟩
  intro x hx
  have e : ∃ y, P (c.state K x) (hist K x) y := ⟨x,hx,rfl,rfl⟩
  simp only [decode,dif_pos e]
  obtain ⟨hy,cs,hs⟩ := e.choose_spec
  funext i
  have eq := congrFun (h _ _ hy hx cs hs) i
  simpa only [val,System.total_path,Int.cast_inj] using eq

theorem correct_slots [Fintype A] (z : Q → Vec d) {j : ℕ}
    (ks : 0 < K) (eq : SamePast M j = SamePast M (K-1))
    (ha : ∀ i p s, |a i p s| ≤ (L:ℤ)) (hb : ∀ i, Defect (stream M (b i)) L)
    (sep : ∀ x y, val M M.o x - val M M.o y ∈ V M z j →
      (∀ i, stream M (a i) x = stream M (a i) y) →
      (∀ i, stream M (b i) x = stream M (b i) y) → val M M.o x = val M M.o y)
    (N : ℕ) :
    ∃ read : Slots Q u v K N L → (List A → ℕ) → Fin d → ℤ, ∀ x : List A, x.length ≤ N →
      read ((registers M a b K N L).state K x) (hist K x) = M.total M.o x := by
  apply decode_by_agreement M
  intro x y lx ly state same
  rw [slots,slots,Prod.mk.injEq,Prod.mk.injEq] at state
  obtain ⟨final,ex,modu⟩ := state
  apply sep
  · rw [V_congr M z eq]
    apply observation_space M z _ final
    simpa only [Nat.sub_add_cancel ks] using same
  · intro i
    have e := congrArg (read (L*N) 1 0) (congrFun ex i)
    exact (direct_read M _ (ha i) lx).symm.trans (e.trans (direct_read M _ (ha i) ly))
  · intro i
    have word (w : List A) (hw : w.length ≤ N) :=
      window_read _ rfl (hb i) ks w hw
    have e := word x lx
    rw [same,congrFun modu i,word y ly] at e
    exact e.symm


end
end SSM.TwoScale

#print axioms SSM.TwoScale.blind
#print axioms SSM.TwoScale.correct_slots
