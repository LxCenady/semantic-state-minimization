import Std

/-! Faithful generalized closed-cover characterization (manuscript Lemma 1).
A history is represented by H; `legal` marks the permitted transitions.
Reads are nonmutating, only admitted queries must get an acceptable answer.
The index is *not* given to the updater. No uniqueness of acceptable answers is assumed.
Option answers allow an empty read class without assuming an inhabitant of Y. -/
namespace SSM
namespace ClosedCovers

universe u
variable {H I A P Z J Y : Type u}

structure Model (H I A P Z J Y : Type u) where
  initial : I → H
  step : H → A → H
  legal : H → A → Prop
  phase : H → P
  index : H → Z
  admits : H → J → Prop
  accepts : H → J → Y → Prop

variable (m : Model H I A P Z J Y)

inductive Reachable : H → Prop where
  | initial (i : I) : Reachable (m.initial i)
  | next {h : H} (a : A) : Reachable h → m.legal h a → Reachable (m.step h a)

structure Machine (n : Nat) where
  initial : I → Fin n
  update : Fin n → P → A → Fin n
  read : Fin n → P → Z → J → Option Y

inductive Runs {n : Nat} (m : Model H I A P Z J Y) (s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n) : H → Fin n → Prop where
  | initial (i : I) : Runs m s (m.initial i) (s.initial i)
  | next {h : H} {l : Fin n} (a : A) : Runs m s h l → m.legal h a →
      Runs m s (m.step h a) (s.update l (m.phase h) a)

structure Implements (n : Nat) : Prop where
  exists_machine : ∃ s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n,
    ∀ h l j, Runs m s h l → m.admits h j → ∃ y, s.read l (m.phase h) (m.index h) j = some y ∧ m.accepts h j y

structure Cover (n : Nat) where
  member : Fin n → H → Prop
  covers : ∀ h, Reachable m h → ∃ l, member l h
  commonRead : ∀ l p z j,
    (∃ h, Reachable m h ∧ member l h ∧ m.phase h = p ∧ m.index h = z ∧ m.admits h j) →
    ∃ y, ∀ h, Reachable m h → member l h → m.phase h = p → m.index h = z → m.admits h j → m.accepts h j y
  closed : ∀ l p a, ∃ l', ∀ h, Reachable m h → member l h → m.phase h = p → m.legal h a → member l' (m.step h a)

theorem runs_reachable {n : Nat} {s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n} {h : H} {l : Fin n}
    (r : Runs m s h l) : Reachable m h := by
  induction r with
  | initial i => exact Reachable.initial i
  | next a r legal ih => exact Reachable.next a ih legal

theorem reachable_has_label {n : Nat} (s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n) {h : H}
    (r : Reachable m h) : ∃ l, Runs m s h l := by
  induction r with
  | initial i => exact ⟨s.initial i, Runs.initial i⟩
  | next a r legal ih =>
    obtain ⟨l, run⟩ := ih
    exact ⟨s.update l _ a, Runs.next a run legal⟩

noncomputable def coverOf {n : Nat} (s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n)
    (ok : ∀ h l j, Runs m s h l → m.admits h j → ∃ y, s.read l (m.phase h) (m.index h) j = some y ∧ m.accepts h j y) : Cover m n where
  member l h := Runs m s h l
  covers h reach := reachable_has_label m s reach
  commonRead := by
    intro l p z j witness
    obtain ⟨h, _, run, hp, hz, admitted⟩ := witness
    obtain ⟨y, read_eq, _⟩ := ok h l j run admitted
    refine ⟨y, ?_⟩
    intro h' _ run' hp' hz' admitted'
    obtain ⟨y', read_eq', good⟩ := ok h' l j run' admitted'
    rw [hp, hz] at read_eq
    rw [hp', hz'] at read_eq'
    have eq : y = y' := Option.some.inj (read_eq.symm.trans read_eq')
    rwa [eq]
  closed := by
    intro l p a
    refine ⟨s.update l p a, ?_⟩
    intro h _ run hp legal
    rw [← hp]
    exact Runs.next a run legal

noncomputable def machineOf {n : Nat} (c : Cover m n) : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n where
  initial i := Classical.choose (c.covers (m.initial i) (Reachable.initial i))
  update l p a := Classical.choose (c.closed l p a)
  read l p z j := by
    classical
    exact if h : ∃ h, Reachable m h ∧ c.member l h ∧ m.phase h = p ∧ m.index h = z ∧ m.admits h j then
      some (Classical.choose (c.commonRead l p z j h)) else none

theorem machineOf_invariant {n : Nat} (c : Cover m n) {h : H} {l : Fin n}
    (r : Runs m (machineOf m c) h l) : c.member l h := by
  induction r with
  | initial i => exact Classical.choose_spec (c.covers (m.initial i) (Reachable.initial i))
  | next a r legal ih =>
    exact Classical.choose_spec (c.closed _ _ a) _ (runs_reachable m r) ih rfl legal

theorem machineOf_correct {n : Nat} (c : Cover m n) : Implements m n := by
  refine ⟨⟨machineOf m c, ?_⟩⟩
  intro h l j run admitted
  have hr := runs_reachable m run
  have mem := machineOf_invariant m c run
  have nonempty : ∃ h', Reachable m h' ∧ c.member l h' ∧ m.phase h' = m.phase h ∧ m.index h' = m.index h ∧ m.admits h' j :=
    ⟨h, hr, mem, rfl, rfl, admitted⟩
  refine ⟨Classical.choose (c.commonRead l (m.phase h) (m.index h) j nonempty), ?_, ?_⟩
  · simp [machineOf, nonempty]
  · exact Classical.choose_spec (c.commonRead l (m.phase h) (m.index h) j nonempty) h hr mem rfl rfl admitted

/-- Manuscript Lemma 1, including public phase, readout-only index,
legal histories, set-valued answers, and the same finite label budget. -/
theorem lemma1_closed_covers (n : Nat) : Implements m n ↔ Nonempty (Cover m n) := by
  constructor
  · intro impl
    obtain ⟨s, ok⟩ := impl.exists_machine
    exact ⟨coverOf m s ok⟩
  · rintro ⟨c⟩
    exact machineOf_correct m c

/-- A common legal update cannot separate labels when their public phases agree. -/
theorem same_label_after_update {n : Nat} {s : Machine (I:=I) (A:=A) (P:=P) (Z:=Z) (J:=J) (Y:=Y) n}
    {h k : H} {l : Fin n} (r1 : Runs m s h l) (r2 : Runs m s k l)
    (a : A) (legal1 : m.legal h a) (legal2 : m.legal k a) (phase_eq : m.phase h = m.phase k) :
    ∃ l', Runs m s (m.step h a) l' ∧ Runs m s (m.step k a) l' := by
  refine ⟨s.update l (m.phase h) a, Runs.next a r1 legal1, ?_⟩
  rw [phase_eq]
  exact Runs.next a r2 legal2

end ClosedCovers
end SSM
#print axioms SSM.ClosedCovers.lemma1_closed_covers
#print axioms SSM.ClosedCovers.same_label_after_update
