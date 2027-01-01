import FDSM

/-! Single phase, full source, arbitrary initial world, local Moore output.
The source reads only (x,s,a), not an unbounded copy of the history.
We count the whole state s. q is the number of permitted messages. -/
namespace FDRelation
variable {X A S Y Z : Type} {q : ℕ}

def Covered (f : X → A → X) (o : X → Y) (r : S → Y)
    (q : ℕ) (C : S → X → Prop) : Prop :=
  (∀ x, ∃ s, C s x) ∧ (∀ s x, C s x → r s = o x) ∧
  ∀ s a, ∃ row : Fin q → S, ∀ x, C s x → ∃ i, C (row i) (f x a)

def run (f : X → A → X) (e : X → S → A → Fin q)
    (d : S → A → Fin q → S) (x : X) (s : S) : List A → X × S
  | [] => (x,s)
  | a :: w => run f e d (f x a) (d s a (e x s a)) w

def Realizable (f : X → A → X) (o : X → Y) (r : S → Y) (q : ℕ) : Prop :=
  ∃ (z : X → S) (e : X → S → A → Fin q) (d : S → A → Fin q → S),
    ∀ x w, r (run f e d x (z x) w).2 = o (run f e d x (z x) w).1

theorem last_step (f : X → A → X) (e : X → S → A → Fin q)
    (d : S → A → Fin q → S) (x : X) (s : S) (a : A) (w : List A) :
    run f e d x s (w ++ [a]) =
      let v := run f e d x s w
      (f v.1 a, d v.2 a (e v.1 v.2 a)) := by
  induction w generalizing x s with
  | nil => rfl
  | cons b w ih => exact ih (f x b) (d s b (e x s b))

theorem cover_iff [NeZero q] (f : X → A → X) (o : X → Y) (r : S → Y) :
    Realizable f o r q ↔ ∃ C, Covered f o r q C := by
  classical
  constructor
  · rintro ⟨z,e,d,h⟩
    let C (s : S) (x : X) := ∃ u w, run f e d u (z u) w = (x,s)
    refine ⟨C, fun x => ⟨z x,x,[],rfl⟩, ?_, ?_⟩
    · rintro s x ⟨u,w,hw⟩
      simpa only [hw] using h u w
    · intro s a
      refine ⟨d s a,?_⟩
      rintro x ⟨u,w,hw⟩
      exact ⟨e x s a,u,w ++ [a],by rw [last_step,hw]⟩
  · rintro ⟨C,start,read,update⟩
    choose z start' using start
    choose d upd using update
    have aux : ∀ x s a, ∃ i, C s x → C (d s a i) (f x a) := by
      intro x s a
      by_cases hx : C s x
      · obtain ⟨i,hi⟩ := upd s a x hx
        exact ⟨i,fun _ => hi⟩
      · exact ⟨0,fun h => (hx h).elim⟩
    choose e good using aux
    refine ⟨z,e,d,fun x w => ?_⟩
    suffices ∀ u s, C s u → r (run f e d u s w).2 = o (run f e d u s w).1 from
      this x (z x) (start' x)
    clear x
    induction w with
    | nil => exact fun u s => read s u
    | cons a w ih => exact fun u s h => ih (f u a) (d s a (e u s a)) (good u s a h)

/-- A surjective observation-preserving action map transports feasibility
in both directions. This uses a full source, not physical address limits. -/
theorem project_iff (f : X → A → X) (o : X → Y) (g : Z → A → Z) (v : Z → Y)
    (r : S → Y) (p : Z → X) (hp : Function.Surjective p)
    (op : ∀ u, v u = o (p u)) (fp : ∀ u a, p (g u a) = f (p u) a) :
    (∃ C, Covered g v r q C) ↔ (∃ C, Covered f o r q C) := by
  constructor
  · rintro ⟨C,start,read,upd⟩
    refine ⟨fun s x => ∃ u, p u = x ∧ C s u,?_,?_,?_⟩
    · intro x
      obtain ⟨u,rfl⟩ := hp x
      obtain ⟨s,hs⟩ := start u
      exact ⟨s,u,rfl,hs⟩
    · rintro s x ⟨u,rfl,hu⟩
      exact (read s u hu).trans (op u)
    · intro s a
      obtain ⟨row,hr⟩ := upd s a
      refine ⟨row,?_⟩
      rintro x ⟨u,rfl,hu⟩
      obtain ⟨i,hi⟩ := hr u hu
      exact ⟨i,g u a,fp u a,hi⟩
  · rintro ⟨C,start,read,upd⟩
    refine ⟨fun s u => C s (p u),fun u => start (p u),
      fun s u hu => (read s (p u) hu).trans (op u).symm,?_⟩
    intro s a
    obtain ⟨row,hr⟩ := upd s a
    exact ⟨row,fun u hu => by simpa only [fp] using hr (p u) hu⟩

/-- Each incidence chooses one successor. The refined worlds form a subtype
of X × S. The refined receiver state is a function of the refined world. -/
theorem lift (f : X → A → X) (o : X → Y) (r : S → Y) (C : S → X → Prop)
    (h : Covered f o r q C) :
    let Z := {u : X × S // C u.2 u.1}
    let p : Z → X := fun u => u.val.1
    let z : Z → S := fun u => u.val.2
    Function.Surjective p ∧ (∀ u, r (z u) = o (p u)) ∧
    ∃ (g : Z → A → Z) (e : Z → A → Fin q) (d : S → A → Fin q → S),
      (∀ u a, p (g u a) = f (p u) a) ∧ ∀ u a, d (z u) a (e u a) = z (g u a) := by
  classical
  let Z := {u : X × S // C u.2 u.1}
  choose d upd using h.2.2
  have aux (u : Z) (a : A) : ∃ i, C (d u.val.2 a i) (f u.val.1 a) :=
    upd u.val.2 a u.val.1 u.property
  choose e good using aux
  refine ⟨?_,fun u => h.2.1 _ _ u.property,
    (fun u a => ⟨(f u.val.1 a,d u.val.2 a (e u a)),good u a⟩),
    e,d,fun _ _ => rfl,fun _ _ => rfl⟩
  intro x
  obtain ⟨s,hs⟩ := h.1 x
  exact ⟨⟨(x,s),hs⟩,rfl⟩

/-- The functional case recovers the canonical wire semantics exactly. -/
theorem fixed_iff {b : ℕ} (f : X → A → X) (o : X → Y) (r : S → Y) (z : X → S) :
    Covered f o r (2^b) (fun s x => z x = s) ↔
      (∀ x, r (z x) = o x) ∧ FDSM.Online f z (fun _ _ => b) := by
  classical
  rw [FDSM.online_step]
  constructor
  · rintro ⟨_,read,upd⟩
    choose d hd using upd
    have aux (x : X) (a : A) : ∃ i, z (f x a) = d (z x) a i := hd (z x) a x rfl
    choose e he using aux
    refine ⟨fun x => read _ _ rfl,fun x a => (e x a).val,
      fun s a i => if hi : i < 2^b then d s a ⟨i,hi⟩ else s,?_⟩
    intro x a
    exact ⟨(e x a).isLt,by simp only [dif_pos (e x a).isLt,Fin.eta,he]⟩
  · rintro ⟨read,e,d,h⟩
    refine ⟨fun x => ⟨_,rfl⟩,?_,?_⟩
    · rintro _ x rfl
      exact read x
    · intro s a
      refine ⟨fun i => d s a i.val,?_⟩
      rintro x hx
      subst s
      exact ⟨⟨e x a,(h x a).1⟩,(h x a).2.symm⟩

#print axioms fixed_iff
#print axioms cover_iff
#print axioms project_iff
#print axioms lift
end FDRelation
