import TwoScaleSpace

/-! Finite reachability and the common-past partition. Each layer uses
only the previous table of ordered pairs and a finite disjunction. -/
namespace SSM.TwoScale.Compute
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}

variable (s : Q → A → Q)

def Reach (p t : Q) : Prop := ∃ w, run s p w = t

theorem here (p : Q) : Reach s p p := ⟨[],rfl⟩

theorem through {p t u : Q} (x : Reach s p t) (y : Reach s t u) : Reach s p u := by
  obtain ⟨v,rfl⟩ := x
  obtain ⟨w,rfl⟩ := y
  exact ⟨v++w,run_append _ _ _ _⟩

def layer : ℕ → Q → Q → Prop
  | 0, p,t => p = t
  | n+1,p,t => p = t ∨ ∃ a, layer n (s p a) t

theorem layer_iff (n : ℕ) (p t : Q) :
    layer s n p t ↔ ∃ w, run s p w = t ∧ w.length ≤ n := by
  induction n generalizing p with
  | zero => simp [layer,run]
  | succ n ih =>
    rw [layer]
    constructor
    · rintro (rfl|⟨a,h⟩)
      · exact ⟨[],rfl,Nat.zero_le _⟩
      obtain ⟨w,hw,l⟩ := (ih _).mp h
      exact ⟨a::w,hw,Nat.succ_le_succ l⟩
    · rintro ⟨_|⟨a,w⟩,h,l⟩
      · exact .inl h
      exact .inr ⟨a,(ih _).mpr ⟨w,h,Nat.le_of_succ_le_succ l⟩⟩

theorem simple_route [Fintype Q] {p t : Q} (h : Reach s p t) :
    ∃ w, run s p w = t ∧ w.length < Fintype.card Q ∧ (states s p w).Nodup := by
  obtain ⟨w,rfl⟩ := h
  let zero : Q → A → ℤ := fun _ _ => 0
  have h0 : AllCyclesZero s zero := by
    intro q v hc
    clear hc
    induction v generalizing q with
    | nil => rfl
    | cons a u ih => rw [score,ih,show zero q a = 0 from rfl,zero_add]
  obtain ⟨v,eq,_,nd⟩ := remove_cycles s zero h0 p w
  have l := Past.length_le _ (Finset.univ : Finset Q).toList nd (by simp)
  rw [states_length,Finset.length_toList,Finset.card_univ] at l
  exact ⟨v,eq,l,nd⟩

theorem reach_iff [Fintype Q] (p t : Q) :
    Reach s p t ↔ layer s (Fintype.card Q-1) p t := by
  rw [layer_iff]
  exact ⟨fun h => (simple_route s h).imp fun _ e => ⟨e.1,Nat.le_sub_one_of_lt e.2.1⟩,
    fun h => h.imp fun _ e => e.1⟩

/-- The image graph can be treated as a deterministic automaton whose
input names the requested target. A nonexistent edge merely stutters. -/
def imageEdge (E : Q → Q → Prop) (p t : Q) : Prop :=
  ∃ u v a, E u v ∧ s u a = p ∧ s v a = t

def move (E : Q → Q → Prop) (p t : Q) := if imageEdge s E p t then t else p

theorem image_closure (j : ℕ) (p t : Q) :
    Past.Block s (j+1) p t ↔ Reach (move s (Past.Block s j)) p t := by
  let g := move s (Past.Block s j)
  have one (x y : Q) (h : imageEdge s (Past.Block s j) x y) : Reach g x y :=
    ⟨[y],by simp [run,g,move,h]⟩
  have back (x y : Q) : Reach g (g x y) x := by
    by_cases hy : imageEdge s (Past.Block s j) x y
    · rw [show g x y = y by simp [g,move,hy]]
      obtain ⟨u,v,a,e,rfl,rfl⟩ := hy
      exact one _ _ ⟨v,u,a,.flip e,rfl,rfl⟩
    · rw [show g x y = x by simp [g,move,hy]]
      exact here _ _
  constructor
  · intro h
    induction h with
    | refl => exact here _ _
    | join _ _ ih ih' => exact through _ ih ih'
    | @flip x y _ ih =>
      obtain ⟨w,rfl⟩ := ih
      clear * - g back w x
      induction w generalizing x with
      | nil => exact here _ _
      | cons a v ih => exact through g ih (back x a)
    | word w hw x y =>
      rcases List.eq_nil_or_concat w with rfl|⟨v,a,rfl⟩
      · simp at hw
      simp only [List.concat_eq_append,List.length_append,List.length_singleton,
        Nat.add_right_cancel_iff] at hw
      simp only [List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact one _ _ ⟨_,_,a,.word v hw x y,rfl,rfl⟩
  · rintro ⟨w,rfl⟩
    induction w generalizing p with
    | nil => exact .refl _
    | cons a w ih =>
      refine Past.Block.join (q:=g p a) ?_ (ih _)
      unfold g move
      split
      · rename_i h
        obtain ⟨u,v,b,e,rfl,rfl⟩ := h
        exact Past.image _ e b
      · exact .refl _

def partition [Fintype Q] : ℕ → Q → Q → Prop
  | 0 => fun _ _ => True
  | n+1 => layer (move s (partition n)) (Fintype.card Q - 1)

theorem partition_eq [Fintype Q] (j : ℕ) : partition s j = Past.Block s j := by
  induction j with
  | zero =>
    ext x y
    exact iff_of_true trivial (.word [] rfl x y)
  | succ j ih =>
    rw [partition,ih]
    ext x y
    rw [image_closure,reach_iff]

theorem partition_cutoff [Fintype Q] (o : Q) (j : ℕ) :
    partition s (min j (Fintype.card Q-1)) = Past.Block s j := by
  rw [partition_eq]
  rcases le_total j (Fintype.card Q-1) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have stable : Past.Stable s (Fintype.card Q-1) := by
    simpa using Past.cutoff s o (Finset.univ : Finset Q).toList (by simp)
  ext x y
  simpa only [Nat.add_sub_of_le h] using
    (Past.plateau s stable (j-(Fintype.card Q-1)) x y).symm

end
end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.reach_iff
#print axioms SSM.TwoScale.Compute.partition_cutoff
