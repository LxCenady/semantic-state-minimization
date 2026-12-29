import RelativeCore

/-! A single, horizon-independent supplementary state, optimal at every cutoff.
The old residual is available to the decoder and to the updater. -/
namespace SSM.Relative
noncomputable section
open SSM.Semantic SSM.Growth
open scoped Classical BigOperators
variable {n : ℕ} {Y Z : Type} (f : Counts n → Y) (g : Counts n → Z)

theorem fibre_same {x y : Counts n} (h : Future f x y) (N : ℕ) :
    fibre f g N x = fibre f g N y := by
  ext v
  have eq (u) : Future f u x ↔ Future f u y := by
    rw [← residual_eq,← residual_eq,(residual_eq _ _ _).mpr h]
  simp only [mem_fibre,eq]

theorem self_mem (x : Counts n) : residual g x ∈ fibre f g (mass x) x :=
  (mem_fibre _ _ _ _ _).mpr ⟨x,le_rfl,fun _ => rfl,rfl⟩

def birth (x : Counts n) (v : Counts n → Z) := sInf {N | v ∈ fibre f g N x}

theorem first_le {x : Counts n} {v : Counts n → Z} {N : ℕ} (hv : v ∈ fibre f g N x) :
    birth f g x v ≤ N := Nat.sInf_le (s:={N | v ∈ fibre f g N x}) hv

theorem seen {x : Counts n} {v : Counts n → Z} {N M : ℕ}
    (hv : v ∈ fibre f g N x) (le : birth f g x v ≤ M) : v ∈ fibre f g M x := by
  have e : v ∈ fibre f g (birth f g x v) x :=
    Nat.sInf_mem (s:={j | v ∈ fibre f g j x}) ⟨N,hv⟩
  obtain ⟨u,hu,rel,h⟩ := (mem_fibre _ _ _ _ _).mp e
  exact (mem_fibre _ _ _ _ _).mpr ⟨u,hu.trans le,rel,h⟩

/-- Any tie breaker injective on reachable target states works. -/
def witness (v : Counts n → Z) : Counts n :=
  if h : ∃ x, residual g x = v then h.choose else 0

theorem witness_out (x : Counts n) :
    residual g (witness g (residual g x)) = residual g x := by
  have h : ∃ u, residual g u = residual g x := ⟨x,rfl⟩
  rw [witness,dif_pos h]
  exact h.choose_spec

def tag (v : Counts n → Z) :=
  (Countable.exists_injective_nat (Counts n)).choose (witness g v)

theorem tag_inj (x y : Counts n) (h : tag g (residual g x) = tag g (residual g y)) :
    residual g x = residual g y := by
  have e := (Countable.exists_injective_nat (Counts n)).choose_spec h
  exact (witness_out g x).symm.trans ((congrArg (residual g) e).trans (witness_out g y))

def earlier (x : Counts n) (u v : Counts n → Z) : Prop :=
  birth f g x u < birth f g x v ∨
  (birth f g x u = birth f g x v ∧ tag g u < tag g v)

def before (x : Counts n) :=
  (fibre f g (mass x) x).filter fun v => earlier f g x v (residual g x)

def ordinal (x : Counts n) := (before f g x).card

theorem earlier_same {x y : Counts n} (h : Future f x y) (u v : Counts n → Z) :
    earlier f g x u v ↔ earlier f g y u v := by
  simp only [earlier,birth,fibre_same f g h]

theorem before_alt {x y : Counts n} (h : Future f x y) (v : Counts n → Z) :
    v ∈ before f g x ↔ (∃ N, v ∈ fibre f g N y) ∧ earlier f g y v (residual g x) := by
  rw [before,Finset.mem_filter,← earlier_same f g h]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨⟨_,by rwa [← fibre_same f g h]⟩,he⟩
  · rintro ⟨⟨N,hv⟩,he⟩
    rw [← fibre_same f g h] at hv
    refine ⟨seen f g hv ?_,he⟩
    have le := first_le f g (self_mem f g x)
    unfold earlier at he
    omega

theorem ordinal_lt {x y : Counts n} (h : Future f x y)
    (lt : earlier f g x (residual g x) (residual g y)) :
    ordinal f g x < ordinal f g y := by
  have flip : Future f y x := fun z => (h z).symm
  have self : Future f x x := fun _ => rfl
  refine Finset.card_lt_card ?_
  have sub : before f g x ⊆ before f g y := by
    intro v hv
    rw [before_alt f g self] at hv
    rw [before_alt f g flip]
    refine ⟨hv.1,?_⟩
    have e := hv.2
    unfold earlier at lt e ⊢
    omega
  rw [Finset.ssubset_iff_of_subset sub]
  refine ⟨residual g x,(before_alt f g flip _).mpr ⟨⟨_,self_mem _ _ _⟩,lt⟩,?_⟩
  simp [before,earlier]

theorem ordinal_exact {x y : Counts n} (h : Future f x y) :
    ordinal f g x = ordinal f g y ↔ Future g x y := by
  constructor
  · intro e
    apply (residual_eq _ _ _).mp
    apply tag_inj
    have ha : ¬ earlier f g x (residual g x) (residual g y) :=
      fun t => (ordinal_lt f g h t).ne e
    have hb : ¬ earlier f g x (residual g y) (residual g x) := by
      rw [earlier_same f g h]
      exact fun t => (ordinal_lt f g (fun z => (h z).symm) t).ne e.symm
    unfold earlier at ha hb
    omega
  · intro rel
    have he : before f g x = before f g y := by
      ext v
      rw [before_alt f g h,before_alt f g (show Future f y y from fun _ => rfl),
        (residual_eq _ _ _).mpr rel]
    exact congrArg Finset.card he

theorem ordinal_bound (x : Counts n) {N : ℕ} (hx : mass x ≤ N) :
    ordinal f g x < ambiguity f g N := by
  apply lt_of_lt_of_le _ ((fibre_le f g _ x).trans (ambiguity_mono _ _ hx))
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (Finset.filter_subset _ _)).mpr ⟨residual g x,self_mem _ _ _,?_⟩)
  simp [earlier]

/-- A representative chosen solely from the old class and the additional code. -/
def pick (s : Counts n → Y) (k : ℕ) : Counts n :=
  if h : ∃ u, residual f u = s ∧ ordinal f g u = k then h.choose else 0

theorem pick_eq (x : Counts n) :
    Future f (pick f g (residual f x) (ordinal f g x)) x ∧
    Future g (pick f g (residual f x) (ordinal f g x)) x := by
  have h : ∃ u, residual f u = residual f x ∧ ordinal f g u = ordinal f g x :=
    ⟨x,rfl,rfl⟩
  rw [pick,dif_pos h]
  have e := (residual_eq _ _ _).mp h.choose_spec.1
  exact ⟨e,(ordinal_exact _ _ e).mp h.choose_spec.2⟩

def recover (s : Counts n → Y) (k : ℕ) := residual g (pick f g s k)

theorem read (x : Counts n) :
    recover f g (residual f x) (ordinal f g x) = residual g x :=
  (residual_eq _ _ _).mpr (pick_eq f g x).2

def step (s : Counts n → Y) (k : ℕ) (delta : Counts n) :=
  ordinal f g (pick f g s k + delta)

theorem update (x delta : Counts n) :
    step f g (residual f x) (ordinal f g x) delta = ordinal f g (x + delta) :=
  (ordinal_exact _ _ (extend f (pick_eq f g x).1 delta)).mpr
    (extend g (pick_eq f g x).2 delta)

def CanSend (N k : ℕ) : Prop :=
  ∃ enc : Counts n → ℕ, ∃ dec : (Counts n → Y) → ℕ → Counts n → Z,
    ∀ x, mass x ≤ N → enc x < k ∧ dec (residual f x) (enc x) = residual g x

theorem exact (N k : ℕ) : CanSend f g N k ↔ ambiguity f g N ≤ k := by
  constructor
  · rintro ⟨enc,dec,ok⟩
    refine Finset.sup_le fun a _ => ?_
    have surj : Set.SurjOn (dec (residual f a)) ↑(Finset.range k) ↑(fibre f g N a) := by
      intro v hv
      obtain ⟨x,hx,e,rfl⟩ := (mem_fibre _ _ _ _ _).mp hv
      obtain ⟨lt,he⟩ := ok x hx
      rw [(residual_eq _ _ _).mpr e] at he
      exact ⟨enc x,Finset.mem_range.mpr lt,he⟩
    simpa using Finset.card_le_card_of_surjOn _ surj
  · intro h
    exact ⟨ordinal f g,recover f g,fun x hx =>
      ⟨(ordinal_bound _ _ _ hx).trans_le h,read _ _ _⟩⟩

theorem fixed_bits_iff (N bits : ℕ) :
    CanSend f g N (2^bits) ↔ ambiguity f g N ≤ 2^bits := exact f g _ _

end
end SSM.Relative
