import Cover
/-! From an installed old code U to a machine that continues forever.
The first packet is chosen without seeing even the first operation. -/
namespace FDRelation
variable {X A S Y P : Type} {q l : ℕ}

def Migration (f : X → A → X) (o : X → Y) (r : S → Y)
    (U : X → P) (l q : ℕ) : Prop :=
  ∃ (tag : X → Fin l) (install : P → Fin l → S)
    (e : X → S → A → Fin q) (d : S → A → Fin q → S),
    ∀ x w, let v := run f e d x (install (U x) (tag x)) w
           r v.2 = o v.1

theorem migration_iff [NeZero q] (f : X → A → X) (o : X → Y) (r : S → Y)
    (U : X → P) :
    Migration f o r U l q ↔ ∃ C, Covered f o r q C ∧
      ∀ p, ∃ row : Fin l → S, ∀ x, U x = p → ∃ j, C (row j) x := by
  classical
  constructor
  · rintro ⟨tag,z,e,d,h⟩
    let C (s : S) (x : X) := ∃ u w, run f e d u (z (U u) (tag u)) w = (x,s)
    refine ⟨C,⟨fun x => ⟨_,x,[],rfl⟩,?_,?_⟩,?_⟩
    · rintro s x ⟨u,w,hw⟩
      simpa only [hw] using h u w
    · intro s a
      refine ⟨d s a,?_⟩
      rintro x ⟨u,w,hw⟩
      exact ⟨e x s a,u,w ++ [a],by rw [last_step,hw]⟩
    · intro p
      refine ⟨z p,?_⟩
      rintro x rfl
      exact ⟨tag x,x,[],rfl⟩
  · rintro ⟨C,h,ins⟩
    choose z hz using ins
    have pick (x : X) : ∃ j, C (z (U x) j) x := hz (U x) x rfl
    choose tag good using pick
    choose d upd using h.2.2
    have aux : ∀ x s a, ∃ i, C s x → C (d s a i) (f x a) := by
      intro x s a
      by_cases hx : C s x
      · obtain ⟨i,hi⟩ := upd s a x hx
        exact ⟨i,fun _ => hi⟩
      · exact ⟨0,fun h' => (hx h').elim⟩
    choose e stay using aux
    refine ⟨tag,z,e,d,fun x w => ?_⟩
    suffices ∀ u s, C s u → r (run f e d u s w).2 = o (run f e d u s w).1 from
      this x _ (good x)
    clear x
    induction w with
    | nil => exact fun u s => h.2.1 s u
    | cons a w ih => exact fun u s h' => ih (f u a) (d s a (e u s a)) (stay u s a h')

theorem no_reply {f : X → A → X} {o : X → Y} {r : S → Y} {C : S → X → Prop}
    (h : Covered f o r 1 C) {x y : X} {s : S} (hx : C s x) (hy : C s y) :
    FutureObs.Same f o x y := by
  intro w
  induction w generalizing x y s with
  | nil => exact (h.2.1 s x hx).symm.trans (h.2.1 s y hy)
  | cons a w ih =>
    obtain ⟨d,upd⟩ := h.2.2 s a
    obtain ⟨i,hi⟩ := upd x hx
    obtain ⟨j,hj⟩ := upd y hy
    have e : i = j := Subsingleton.elim _ _
    subst j
    exact ih hi hj

#print axioms migration_iff
#print axioms no_reply
end FDRelation
