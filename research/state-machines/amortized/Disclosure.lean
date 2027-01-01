import StarMachine

/-! A counting argument for fixed rotation. Enumerate codes, not pairs
of random permutations. Orbit starts and jumps are disclosed explicitly. -/
noncomputable section
open Finset FDBlock
namespace FDStar
variable {V : Type} [Fintype V] [DecidableEq V] {s p : Equiv.Perm V}
abbrev Bin (t : ℕ) := Option (Fin t)
abbrev Bit := Fin 2
abbrev Row (t : ℕ) := Fin t → Bit → Bin t
variable {t L A M : ℕ}
def Starts (s : Equiv.Perm V) (D : Finset V) :=
  ∀ x : V, ∃ y ∈ D, ∃ k : ℕ, (s : V → V)^[k] y = x

def edgeRow (c : V → Bin t) (s : Equiv.Perm V) (r : Row t) (h : V → Bit) :=
  ∀ x i, c x = some i → c (s x) = r i (h x)

def tracked (c : V → Bin t) (s : Equiv.Perm V) (J : Finset V) :=
  ∀ x, c x = none → c (s x) ≠ none → s x ∈ J

def small (c : V → Bin t) (x : V) (M : ℕ) :=
  c x ≠ none ∧ (cell c (c x)).card ≤ M

def possible (s p : Equiv.Perm V) (t L A M : ℕ) :=
  ∃ (c : V → Bin t) (u v : Row t) (d e : V → Bit) (J H : Finset V),
    (∀ i, ∃ x, c x = some i) ∧ edgeRow c s u d ∧ edgeRow c p v e ∧
    Starts s J ∧ tracked c s J ∧ J.card ≤ L ∧
    H.card = A ∧ ∀ x ∈ H, c x ≠ none ∧ small c (p x) M

/-- Canonical dictionary for naming vertices in a small cell. -/
def atIndex (T : Finset V) (x : V) (m : ℕ) : ℕ :=
  if hx : x ∈ T then (T.equivFin ⟨x,hx⟩).val % m else 0

omit [Fintype V] in
lemma index_inj {T : Finset V} {x y : V} (hx : x ∈ T) (hy : y ∈ T)
    (h : T.card ≤ M) (eq : atIndex T x M = atIndex T y M) : x = y := by
  rw [atIndex,dif_pos hx,atIndex,dif_pos hy,Nat.mod_eq_of_lt (lt_of_lt_of_le (Fin.isLt _) h),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Fin.isLt _) h)] at eq
  exact congrArg Subtype.val (T.equivFin.injective (Fin.ext eq))

def recall (T : Finset V) (i : ℕ) (d : Bin t) (c : V → Bin t) : Bin t :=
  if hi : i < T.card then c (T.equivFin.symm ⟨i,hi⟩).val else d

omit [Fintype V] in
lemma recall_ok {T : Finset V} {x : V} (hx : x ∈ T) (h : T.card ≤ L)
    (c : V → Bin t) : recall T (atIndex T x L) none c = c x := by
  unfold atIndex
  rw [dif_pos hx,Nat.mod_eq_of_lt (lt_of_lt_of_le (Fin.isLt _) h)]
  simp [recall]

/-- M ≥ 1 allows unused offsets. The number of raw vertex slots
is exactly the number of non-hits. -/
abbrev Ticket (V : Type) [Fintype V] (t L A M : ℕ) :=
  Row t × Row t × (V → Bit) × (V → Bit) × Finset V × Finset V ×
    (Fin L → Bin t) × (Fin A → Fin M) × (Fin (Fintype.card V - A) → V)

def restore (T : Finset V) (m : ℕ) (q : Fin m → V) (x : V) :=
  if h : atIndex T x m < m then q ⟨atIndex T x m,h⟩ else x

omit [Fintype V] in
lemma save_set (T : Finset V) (h : T.card = A) (f : V → V) :
    ∃ q : Fin A → V, ∀ x ∈ T, restore T A q x = f x := by
  subst A
  refine ⟨fun i => f (T.equivFin.symm i).val,fun x hx => ?_⟩
  simp [restore,atIndex,hx,Nat.mod_eq_of_lt (Fin.isLt _)]

def Valid (s p : Equiv.Perm V) (c : V → Bin t) (k : Ticket V t L A M) :=
  let (u,v,d,e,J,H,a,b,f) := k
  edgeRow c s u d ∧ edgeRow c p v e ∧ Starts s J ∧ tracked c s J ∧
    J.card ≤ L ∧ (∀ i : Fin L, a i = recall J i none c) ∧ H.card = A ∧
    (∀ x ∈ H, c x ≠ none ∧ small c (p x) M ∧
      ∀ i : Fin A, i.val = atIndex H x A → (b i).val = atIndex (cell c (c (p x))) (p x) M) ∧
    (∀ x ∈ univ \ H, restore (univ \ H) (Fintype.card V - A) f x = p x)

lemma issue (h : possible s p t L A M) (hm : 0 < M) :
    ∃ c : V → Bin t, (∀ i, ∃ x, c x = some i) ∧ ∃ k : Ticket V t L A M, Valid s p c k := by
  obtain ⟨c,u,v,d,e,J,H,onto,hr,hr',hs,hj,hl,ha,hh⟩ := h
  have hc := card_sdiff_add_card_eq_card (subset_univ H)
  rw [card_univ,ha] at hc
  obtain ⟨f,hf⟩ := save_set (univ \ H) (show (univ \ H).card = Fintype.card V - A by omega) p
  subst A
  let a (i : Fin L) := recall J i none c
  let b (i : Fin H.card) : Fin M :=
    let x := p (H.equivFin.symm i).val
    ⟨atIndex (cell c (c x)) x M,by
      unfold atIndex
      split
      · exact Nat.mod_lt _ hm
      · exact hm⟩
  refine ⟨c,onto,⟨u,v,d,e,J,H,a,b,f⟩,hr,hr',hs,hj,hl,fun _ => rfl,rfl,?_,hf⟩
  intro x hx
  refine ⟨(hh x hx).1,(hh x hx).2,?_⟩
  intro i he
  have hi : i = H.equivFin ⟨x,hx⟩ := Fin.ext (by simpa [atIndex,hx,Nat.mod_eq_of_lt (Fin.isLt _)] using he)
  simp [hi,b]

lemma decode {p' : Equiv.Perm V} {c c' : V → Bin t} {k : Ticket V t L A M}
    (h : Valid s p c k) (h' : Valid s p' c' k) : c = c' ∧ p = p' := by
  rcases k with ⟨u,v,d,e,J,H,a,b,f⟩
  obtain ⟨hs,hp,hD,hj,hl,ha,hA,hb,hf⟩ := h
  obtain ⟨hs',hp',_,hj',_,ha',_,hb',hf'⟩ := h'
  have he (x) (hx : x ∈ J) : c x = c' x := by
    have hi : atIndex J x L < L := by
      rw [atIndex,dif_pos hx]
      exact Nat.mod_lt _ ((card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)).trans_le hl)
    have h := (ha ⟨_,hi⟩).symm.trans (ha' ⟨_,hi⟩)
    simpa only [recall_ok hx hl] using h
  have eq : c = c' := by
    funext x
    obtain ⟨y,hy,n,rfl⟩ := hD x
    induction n with
    | zero => exact he y hy
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize hx : (s : V → V)^[n] y = w at *
      cases h1 : c w with
      | some i => exact (hs _ _ h1).trans (hs' _ _ (ih.symm.trans h1)).symm
      | none =>
        by_cases h2 : s w ∈ J
        · exact he _ h2
        · exact (not_not.mp (mt (hj w h1) h2)).trans
            (not_not.mp (mt (hj' w (ih.symm.trans h1)) h2)).symm
  subst c'
  refine ⟨rfl,Equiv.ext fun x => ?_⟩
  by_cases hx : x ∈ H
  · obtain ⟨h1,⟨_,hm⟩,h2⟩ := hb x hx
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h1
    have ht := (hp _ _ hi).trans (hp' _ _ hi).symm
    have hix : atIndex H x A < A := by
      subst A
      simp [atIndex,hx,Nat.mod_eq_of_lt (Fin.isLt _)]
    apply index_inj (T := cell c (c (p x))) (by simp) (by simp [ht]) hm
    have h3 := (h2 ⟨_,hix⟩ rfl).symm.trans ((hb' x hx).2.2 ⟨_,hix⟩ rfl)
    rwa [← ht] at h3
  · exact (hf x (by simp [hx])).symm.trans (hf' x (by simp [hx]))

#print axioms decode
end FDStar
