import Std

/- Equivalence closure of all pairs reached after a common j-letter word.
   No connectivity or alphabet size assumptions are needed for this cutoff. -/
namespace Past
variable {Q A : Type} (step : Q → A → Q)

inductive Block (n : Nat) : Q → Q → Prop where
  | refl (p) : Block n p p
  | flip {p q} : Block n p q → Block n q p
  | join {p q r} : Block n p q → Block n q r → Block n p r
  | word (w : List A) (hw : w.length = n) (p q : Q) :
      Block n (w.foldl step p) (w.foldl step q)

theorem image {n : Nat} {p q : Q} (h : Block step n p q) (a : A) :
    Block step (n+1) (step p a) (step q a) := by
  induction h with
  | refl => exact .refl _
  | flip _ ih => exact .flip ih
  | join _ _ i j => exact .join i j
  | word w hw p q =>
    simpa [List.foldl_append] using
      Block.word (step:=step) (n:=n+1) (w++[a]) (by simp [hw]) p q

theorem finer {n : Nat} {p q : Q} (h : Block step (n+1) p q) :
    Block step n p q := by
  induction h with
  | refl => exact .refl _
  | flip _ ih => exact .flip ih
  | join _ _ i j => exact .join i j
  | word w hw p q =>
    cases w with
    | nil => simp at hw
    | cons a u =>
      simp at hw
      exact Block.word u hw (step p a) (step q a)

-- Equality at one step forces equality at the next.
def Stable (n : Nat) := ∀ p q, Block step n p q → Block step (n+1) p q

theorem next {n : Nat} (h : Stable step n) : Stable step (n+1) := by
  intro p q b
  induction b with
  | refl => exact .refl _
  | flip _ ih => exact .flip ih
  | join _ _ i j => exact .join i j
  | word w hw p q =>
    rcases List.eq_nil_or_concat w with rfl|⟨u,a,rfl⟩
    · simp at hw
    · simp only [List.concat_eq_append,List.length_append,List.length_cons,
        List.length_nil,Nat.zero_add,Nat.add_right_cancel_iff] at hw
      simpa [List.foldl_append] using
        image step (h _ _ (Block.word u hw p q)) a

theorem plateau {n : Nat} (h : Stable step n) (k : Nat) (p q : Q) :
    Block step (n+k) p q ↔ Block step n p q := by
  have all : ∀ t, Stable step (n+t) := by
    intro t
    induction t with
    | zero => exact h
    | succ t ih => exact next step ih
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact Iff.trans ⟨fun b => finer step b, all k p q⟩ ih

-- If a block splits then at least one of its two separated members
-- can be added to a list of representatives of the previous partition.
theorem growth {n : Nat} (h : ¬Stable step n) (xs : List Q)
    (distinct : xs.Pairwise (fun p q => ¬Block step n p q)) :
    ∃ y, (y::xs).Pairwise (fun p q => ¬Block step (n+1) p q) := by
  classical
  have rest : xs.Pairwise (fun p q => ¬Block step (n+1) p q) :=
    distinct.imp (fun d e => d (finer step e))
  apply Classical.byContradiction
  intro bad
  have covers : ∀ p, ∃ q ∈ xs, Block step (n+1) p q := by
    intro p
    apply Classical.byContradiction
    intro miss
    exact bad ⟨p,List.pairwise_cons.mpr ⟨fun q hq eq => miss ⟨q,hq,eq⟩,rest⟩⟩
  apply h
  intro p q pq
  obtain ⟨x,hx,px⟩ := covers p
  obtain ⟨y,hy,qy⟩ := covers q
  have same : Block step n x y :=
    .join (.flip (finer step px)) (.join pq (finer step qy))
  have uniq : ∀ l : List Q, l.Pairwise (fun u v => ¬Block step n u v) →
      x ∈ l → y ∈ l → x=y := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro e u v
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp e
      rcases List.mem_cons.mp u with rfl|hu
      · rcases List.mem_cons.mp v with rfl|hv
        · rfl
        · exact False.elim (head _ hv same)
      · rcases List.mem_cons.mp v with rfl|hv
        · exact False.elim (head _ hu (.flip same))
        · exact ih tail hu hv
  have e := uniq xs distinct hx hy
  subst y
  exact .join px (.flip qy)

theorem length_le (xs all : List Q) (distinct : xs.Pairwise Ne)
    (sub : ∀ p ∈ xs, p ∈ all) : xs.length ≤ all.length := by
  classical
  induction xs generalizing all with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨diff,tail⟩ := List.pairwise_cons.mp distinct
    have keep : p ∈ all := sub p (by simp)
    have le := ih (all.erase p) tail (by
      intro a ha
      exact (List.mem_erase_of_ne (Ne.symm (diff a ha))).mpr (sub a (by simp [ha])))
    rw [List.length_erase_of_mem keep] at le
    cases all with
    | nil => simp at keep
    | cons a l => simp at le ⊢; omega

theorem cutoff (init : Q) (states : List Q) (full : ∀ p, p ∈ states) :
    Stable step (states.length-1) := by
  classical
  have many : ∀ n, (∀ i, i<n → ¬Stable step i) →
      ∃ l : List Q, l.length=n+1 ∧ l.Pairwise (fun p q => ¬Block step n p q) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨[init],rfl,by simp⟩
    | succ n ih =>
      intro h
      obtain ⟨xs,size,distinct⟩ := ih (fun i t => h i (by omega))
      obtain ⟨y,new⟩ := growth step (h n (by omega)) xs distinct
      exact ⟨y::xs,by simp [size],new⟩
  apply Classical.byContradiction
  intro bad
  have earlier : ∀ i, i<states.length → ¬Stable step i := by
    intro i hi h
    have all : ∀ t, Stable step (i+t) := by
      intro t
      induction t with
      | zero => exact h
      | succ t ih => exact next step ih
    have eq : states.length-1=i+(states.length-1-i) := by omega
    exact bad (eq.symm ▸ all (states.length-1-i))
  obtain ⟨xs,hx,d⟩ := many _ earlier
  have nd : xs.Pairwise Ne := by
    apply List.Pairwise.imp _ d
    intro p q h e
    subst q
    exact h (.refl p)
  have bound := length_le xs states nd (fun p _ => full p)
  omega

#print axioms image
#print axioms finer
#print axioms next
#print axioms plateau
#print axioms growth
#print axioms cutoff
end Past
