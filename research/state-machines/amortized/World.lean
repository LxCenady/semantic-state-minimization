import ProbeBound
import Compile

/-! Lower-bound family. We use 3^b fresh output names for the reveal
representatives. This constant padding makes the reveal total and injective
within a group without a choice of reutilised names. -/
noncomputable section
open Finset Real FDRelation
namespace FDBlock.Letter
variable {b n l m : ℕ} {g : Gate b}
abbrev Pos (n l : ℕ) := Fin (n+1) × Fin l
abbrev Root (b n l : ℕ) := Pos n l → Word b × Word b
abbrev Witness (g : Gate b) := ↥(univ.image (value g))
abbrev Dummy (b : ℕ) := Fin b → Fin 3
abbrev World (g : Gate b) (n l : ℕ) := Root b n l ⊕ Witness g ⊕ Dummy b
abbrev Out (b : ℕ) := Unit ⊕ Word b ⊕ Dummy b
abbrev Act (b l : ℕ) := Option (Option (Fin l × Word b))

def see : World g n l → Out b
  | .inl _ => .inl ()
  | .inr (.inl v) => .inr (.inl v.val.1)
  | .inr (.inr y) => .inr (.inr y)

def join (i u j : Word b) : Joint b := (i, fun k => (u k,j k))
def mid (g : Gate b) (x : Joint b) : Witness g :=
  ⟨value g x,mem_image_of_mem _ (mem_univ _)⟩
def shift (x : Root b n l) : Root b n l := fun p =>
  x (⟨(p.1.val+1)%(n+1), Nat.mod_lt _ (by omega)⟩,p.2)
def step : World g n l → Act b l → World g n l
  | .inl x, none => .inl (shift x)
  | .inl x, some (some (c,j)) =>
    .inr (.inl (mid g (join (x (0,c)).1 (x (0,c)).2 j)))
  | .inr (.inl y), some none => .inr (.inr y.val.2)
  | x,_ => x

lemma onto : Function.Surjective (see (g := g) (n := n) (l := l)) := by
  rintro (_|i|y)
  · exact ⟨.inl (fun _ => (fun _ => false, fun _ => false)),rfl⟩
  · exact ⟨.inr (.inl (mid g (i,fun _ => (false,false)))),rfl⟩
  · exact ⟨.inr (.inr y),rfl⟩

abbrev Label (a : Word b) := ↥(active a) → Bool
abbrev Hist (g : Gate b) := Unit ⊕ (Σ i, Label (g i)) ⊕ Dummy b
def project (a j : Word b) : Label a := fun k => j k.val
def expand (a : Word b) (p : Label a) : Word b :=
  fun k => if hk : k ∈ active a then p ⟨k,hk⟩ else false

lemma mask (g : Gate b) (x : Joint b) :
    value g (join x.1 (priv x) (expand (g x.1) (project (g x.1) (pub x)))) = value g x := by
  refine Prod.ext rfl (funext fun k => ?_)
  change tri (g x.1 k) (_, expand _ _ k) = _
  by_cases h : g x.1 k = true
  · simp [expand,active,h,project,priv,pub,value,symbol]
  · simp [expand,active,h,priv,value,symbol,tri]

def histRead : Hist g → Out b
  | .inl _ => .inl ()
  | .inr (.inl p) => .inr (.inl p.1)
  | .inr (.inr y) => .inr (.inr y)

def holds : Hist g → World g n l → Prop
  | .inl _, .inl _ => True
  | .inr (.inl p), .inr (.inl y) =>
    ∃ u, value g (join p.1 u (expand (g p.1) p.2)) = y.val
  | .inr (.inr t), .inr (.inr y) => t = y
  | _,_ => False

lemma assign (x : Joint b) :
    holds (n := n) (l := l) (.inr (.inl ⟨x.1,project (g x.1) (pub x)⟩))
      (.inr (.inl (mid g x))) := ⟨priv x,mask g x⟩

theorem history (g : Gate b) (n l : ℕ) :
    Covered (@step b n l g) see histRead (2^b) holds := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Word b) = 2^b by simp [Word,Fintype.card_fun])
  refine ⟨?_,?_,?_⟩
  · rintro (x|⟨v,hv⟩|y)
    · exact ⟨.inl (),trivial⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact ⟨_,assign x⟩
    · exact ⟨.inr (.inr y),rfl⟩
  · rintro (_|p|t) (x|v|y) h <;> simp only [holds,histRead,see] at *
    · obtain ⟨u,he⟩ := h
      rw [← he]; rfl
    · rw [h]
  · rintro (_|p|t) a
    · rcases a with _|(_|⟨c,j⟩)
      · exact ⟨fun _ => .inl (),by rintro (x|v|y) h <;> simp [holds,step] at *⟩
      · exact ⟨fun _ => .inl (),by rintro (x|v|y) h <;> simp [holds,step] at *⟩
      · refine ⟨fun k => .inr (.inl ⟨e.symm k,project (g (e.symm k)) j⟩),?_⟩
        rintro (x|v|y) h
        · refine ⟨e (x (0,c)).1,?_⟩
          dsimp only
          rw [Equiv.symm_apply_apply]
          exact assign (join (x (0,c)).1 (x (0,c)).2 j)
        · exact False.elim h
        · exact False.elim h
    · rcases a with _|(_|a)
      · exact ⟨fun _ => .inr (.inl p),by rintro (x|v|y) h <;> simp [holds,step] at *; exact h⟩
      · refine ⟨fun k => .inr (.inr (value g (join p.1 (e.symm k) (expand (g p.1) p.2))).2),?_⟩
        rintro (x|v|y) h
        · exact False.elim h
        · obtain ⟨u,hu⟩ := h
          refine ⟨e u,?_⟩
          dsimp only
          rw [Equiv.symm_apply_apply,hu]; rfl
        · exact False.elim h
      · exact ⟨fun _ => .inr (.inl p),by rintro (x|v|y) h <;> simp [holds,step] at *; exact h⟩
    · exact ⟨fun _ => .inr (.inr t),by rintro (x|v|y) h <;> simp [holds,step] at *; exact h⟩

def excess (g : Gate b) := ∑ i, (2^(active (g i)).card - 1 : ℕ)
theorem history_size (g : Gate b) :
    Fintype.card (Hist g) = Fintype.card (Out b) + excess g := by
  have h : ∑ i, 2^(active (g i)).card = excess g + Fintype.card (Word b) := by
    unfold excess
    have he : Fintype.card (Word b) = ∑ _i : Word b, (1 : ℕ) := by simp
    rw [he,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (Nat.sub_add_cancel (show 1 ≤ 2^(active (g i)).card from Nat.one_le_pow _ _ (by decide))).symm)
  simp only [Hist, Out, Fintype.card_sum, Fintype.card_sigma, Label,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_bool,h]
  omega

#print axioms history
#print axioms history_size
end FDBlock.Letter
