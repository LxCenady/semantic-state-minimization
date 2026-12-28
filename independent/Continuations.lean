import ClosedCovers

/-! A distinguishing continuation must preserve public observations at
updates. A shared final answer needs simultaneous agreement on the query. -/
namespace SSM.ClosedCovers
universe u
variable {H I A P Z J Y : Type u} (m : Model H I A P Z J Y)

inductive Together : H → H → List A → H → H → Prop where
  | nil (h k) : Together h k [] h k
  | cons {h k r s : H} {w : List A} (a : A) :
      m.legal h a → m.legal k a → m.phase h = m.phase k →
      Together (m.step h a) (m.step k a) w r s → Together h k (a::w) r s

variable {n : Nat} {s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n}
    {h k r t : H} {l : Fin n} {w : List A}

theorem continuation (p : Together m h k w r t)
    (a : Runs m s h l) (b : Runs m s k l) :
    ∃ l', Runs m s r l' ∧ Runs m s t l' := by
  induction p generalizing l with
  | nil => exact ⟨l,a,b⟩
  | cons x ha hb hp _ ih =>
    obtain ⟨_,a',b'⟩ := same_label_after_update m a b x ha hb hp
    exact ih a' b'

theorem common_answer (ok : ∀ x q j, Runs m s x q → m.admits x j →
    ∃ y, s.read q (m.phase x) (m.index x) j = some y ∧ m.accepts x j y)
    (p : Together m h k w r t) (a : Runs m s h l) (b : Runs m s k l)
    (hp : m.phase r = m.phase t) (hz : m.index r = m.index t)
    (j : J) (hr : m.admits r j) (ht : m.admits t j) :
    ∃ y, m.accepts r j y ∧ m.accepts t j y := by
  obtain ⟨q,ar,bt⟩ := continuation m p a b
  obtain ⟨y,ey,ay⟩ := ok r q j ar hr
  obtain ⟨z,ez,az⟩ := ok t q j bt ht
  rw [hp,hz] at ey
  have e := Option.some.inj (ey.symm.trans ez)
  exact ⟨y,ay,e.symm ▸ az⟩

/-- Three two-element answer sets. Pairwise overlap cannot justify one label. -/
theorem pairwise_insufficient :
    (∀ i j : Fin 3, ∃ y : Fin 3, y ≠ i ∧ y ≠ j) ∧
    ¬ (∃ y : Fin 3, ∀ i : Fin 3, y ≠ i) := by
  constructor
  · intro i j
    by_cases h : i = 0 ∨ j = 0
    · by_cases k : i = 1 ∨ j = 1
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  · rintro ⟨y,h⟩
    exact h y rfl

end SSM.ClosedCovers
#print axioms SSM.ClosedCovers.common_answer
#print axioms SSM.ClosedCovers.pairwise_insufficient
