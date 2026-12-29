import TwoScaleRealization

/-! A local replacement at an arbitrary common past. A padded return path
turns both alternatives into closed words. Its cost is charged as a vertex
potential. The remaining public change depends on the shared past alone. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

variable [Nonempty A]

def tailPath (l : ℕ) (p : Q) :=
  link M (run M.step p (pad A l)) M.o ++ pad A l

def back (l : ℕ) (p : Q) := pad A l ++ tailPath M l p

theorem back_run (l : ℕ) (p : Q) : run M.step p (back M l p) = root M l := by
  rw [back,tailPath,run_append,run_append,link_ok]
  rfl

theorem back_close (l : ℕ) (w : List A) (p : Q) (e : run M.step (root M l) w = p) :
    Closed M l (w ++ back M l p) := by
  refine ⟨by rw [run_append,e,back_run],?_⟩
  rw [back,tailPath,← List.append_assoc,← List.append_assoc,← List.append_assoc,
    past_append _ (pad A l) (pad_len A l).ge,pad_past]

theorem back_signal (l : ℕ) (p : Q) (x : List A) :
    signal l (x++back M l p) =
      signal l (x++pad A l) + (signal l (back M l p) - signal l (pad A l)) := by
  have eq := signal_balance (past_append x (pad A l) (pad_len A l).ge) (tailPath M l p)
  rw [back,← List.append_assoc,← eq]
  abel

def potential (l : ℕ) (p : Q) : Charge A d :=
  (val M p (back M l p),signal l (back M l p))

def gain (p : Q) (a : A) (l : ℕ) : Charge A d :=
  (pay M p a,0) - potential M l p + potential M l (M.step p a)

def bump (l : ℕ) (s : List A) (a : A) : Signal A :=
  signal l (s++[a]++pad A l) - signal l (s++pad A l)

theorem bump_eq {l : ℕ} {w s : List A} (a : A) (e : past l w = past l s) :
    bump l w a = bump l s a := by
  have x := signal_balance e ([a] ++ pad A l)
  have y := signal_balance e (pad A l)
  rw [← List.append_assoc,← List.append_assoc] at x
  rw [bump,bump]
  exact (sub_sub_sub_cancel_right _ _ (signal l w)).symm.trans
    ((congrArg₂ (· - ·) x y).trans (sub_sub_sub_cancel_right _ _ _))

theorem comparison {l : ℕ} {w s : List A} {p : Q} (a : A)
    (ep : run M.step (root M l) w = p) (es : past l (pad A l ++ w) = past l s) :
    price M l (w++[a]++back M l (M.step p a)) - price M l (w++back M l p) =
      gain M p a l + (0,bump l s a) := by
  apply Prod.ext
  · have one : val M p [a] = pay M p a := by simp [val,path,pay]
    have r : run M.step p [a] = M.step p a := rfl
    simp only [price,gain,potential,Prod.fst_sub,Prod.fst_add,val_append,run_append,ep,r,one]
    abel
  · rw [← bump_eq a es]
    simp only [price,gain,potential,Prod.snd_sub,Prod.snd_add,← List.append_assoc]
    rw [back_signal,back_signal]
    unfold bump
    abel

theorem detour_length {l B : ℕ} (bound : ∀ p q, (link M p q).length ≤ B)
    (u : Q) {s : List A} (hs : s.length = l) (p : Q) (a : A) :
    let w := link M (root M l) u ++ s
    (w++[a]++back M l (M.step p a)).length+(w++back M l p).length ≤ (4*B+6)*(l+1) := by
  have t := bound (root M l) u
  have v := bound (run M.step p (pad A l)) M.o
  have z := bound (run M.step (M.step p a) (pad A l)) M.o
  simp only [back,tailPath,List.length_append,List.length_cons,List.length_nil,pad_len,hs]
  nlinarith [Nat.zero_le (B*l)]

theorem detour {l B : ℕ} (bound : ∀ p q, (link M p q).length ≤ B)
    (u : Q) {s : List A} (hs : s.length = l) {p : Q} (ep : run M.step u s = p) (a : A) :
    Aligned M (4*B+6) l (gain M p a l + (0,bump l s a)) := by
  let w := link M (root M l) u ++ s
  have e : run M.step (root M l) w = p := by unfold w; rw [run_append,link_ok,ep]
  have f : run M.step (root M l) (w++[a]) = M.step p a := by rw [run_append,e]; rfl
  have last : past l (pad A l ++ w) = past l s := by
    unfold w
    rw [← List.append_assoc,past_append _ s hs.ge]
  exact ⟨_,_,back_close M _ _ _ f,back_close M _ _ _ e,detour_length M bound u hs p a,
    comparison M a e last⟩

end
end SSM.TwoScale

#print axioms SSM.TwoScale.detour
