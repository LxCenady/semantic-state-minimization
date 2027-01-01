import Transcript

/-! The unpadded one-bit example. Use three ordinary representatives
rather than adding three names. -/
noncomputable section
open Finset Real FDRelation
namespace FDBlock.Letter.Mini
variable {n l m : ℕ} {g : Gate 1}
abbrev X (g : Gate 1) (n l : ℕ) := Root 1 n l ⊕ Witness g
abbrev Y := Unit ⊕ Word 1
abbrev S (g : Gate 1) := Unit ⊕ (Σ i, Label (g i))
def incl : X g n l → World g n l := Sum.map id Sum.inl
def inc : S g → Hist g := Sum.map id Sum.inl
def obs : X g n l → Y := Sum.map (fun _ => ()) (fun v => v.val.1)
def out : S g → Y := Sum.map id Sigma.fst
def rep (g : Gate 1) : Y → X g n l
  | .inl _ => .inl (fun _ => (fun _ => false,fun _ => false))
  | .inr i => .inr (mid g (i,fun _ => (false,false)))
lemma obs_rep (y : Y) : obs (rep (n := n) (l := l) g y) = y := by cases y <;> rfl
def name : Dummy 1 ≃ Y := Fintype.equivOfCardEq (by simp [Dummy,Y,Word,Fintype.card_fun])
def retract : World g n l → X g n l
  | .inl x => .inl x
  | .inr (.inl y) => .inr y
  | .inr (.inr u) => rep g (name u)
def move (x : X g n l) (a : Act 1 l) := retract (step (incl x) a)
def member (s : S g) (x : X g n l) := holds (inc s) (incl x)

lemma start (x : X g n l) : ∃ s, member s x := by
  rcases x with x|⟨y,hy⟩
  · exact ⟨.inl (),trivial⟩
  · obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact ⟨.inr ⟨u.1,project (g u.1) (pub u)⟩, assign u⟩

theorem history_small (g : Gate 1) (n l : ℕ) :
    Covered (move (g := g) (n := n) (l := l)) obs out 2 member := by
  classical
  choose a ha using (start (g := g) (n := n) (l := l))
  let forget : Hist g → S g
    | .inl u => .inl u
    | .inr (.inl p) => .inr p
    | .inr (.inr u) => a (rep g (name u))
  have h (s : Hist g) (x : World g n l) : holds s x → member (forget s) (retract x) := by
    rcases s with u|p|u <;> rcases x with x|v|y
    all_goals try exact id
    all_goals try exact fun h => False.elim h
    intro h
    change u = y at h
    subst y
    exact ha _
  refine ⟨start,?_,?_⟩
  · intro s x hx
    have ht := (history g n l).2.1 (inc s) (incl x) hx
    rcases s with u|p <;> rcases x with x|v <;> simp [incl,inc,histRead,see,obs,out] at ht ⊢
    exact ht
  · intro s w
    obtain ⟨row,hr⟩ := (history g n l).2.2 (inc s) w
    refine ⟨fun i => forget (row i),fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hr _ hx
    exact ⟨i,h _ _ hi⟩

lemma strip (x : World g n l) (h : eligible x) : incl (retract x) = x := by
  rcases x with _|_|_
  · rfl
  · rfl
  · exact False.elim h

theorem small_lower {T : Type} [Fintype T] {z : (Fin m → X g n 16) → T}
    {ρ : T → Fin m → Y} (h : Canon (batch move) (read obs) (2^m) z ρ)
    (hg : gain g = 1/2) :
    (m:ℝ) * (n+2) * log 2 ≤ log (Fintype.card T) := by
  classical
  let z' (x : Fin m → World g n 16) := z (retract ∘ x)
  have h' : Canon (batch move) (read obs) ((2^1)^m) z ρ := by simpa using h
  choose row hr using h'.2.2
  have own (x) (a) : ∃ i, z (batch move x a) = row (z x) a i := hr (z x) a x rfl
  choose msg he using own
  have hh : ((n:ℝ)+1)*↑(16:ℕ)*m*gain g*log 2/4 ≤
      log (Fintype.card T) + n*(m*(↑(1:ℕ)*log 2)) := by
    have vis (x y) (eq : z' x = z' y) : read obs (retract ∘ x) = read obs (retract ∘ y) :=
      (h.2.1 _ _ eq).symm.trans (h.2.1 _ _ rfl)
    apply transcript_bound (z := z') row (fun x a => msg (retract ∘ x) a)
    · intro x a hx
      have em : retract ∘ batch step x a = batch move (retract ∘ x) a := by
        funext i
        simp [batch,move,strip _ (hx i)]
      unfold z'
      rw [em,he]
    · exact fun x y e => funext fun i => Sum.inr.inj (congrFun (vis _ _ e) i)
    · intro x y e i
      have ht : obs (rep (n := n) (l := 16) g (name (value g (x i)).2)) =
          obs (rep g (name (value g (y i)).2)) := congrFun (vis _ _ e) i
      rw [obs_rep,obs_rep] at ht
      exact name.injective ht
  rw [hg,Nat.cast_one,Nat.cast_ofNat] at hh
  linarith

theorem one_bit (n : ℕ) :
    ∃ g : Gate 1, Fintype.card Y = 3 ∧ Fintype.card (S g) = 4 ∧
      Fintype.card (Act 1 16) = 34 ∧ (Function.Surjective (obs (g := g) (n := n) (l := 16))) ∧
      Covered (move (g := g) (n := n) (l := 16)) obs out 2 member ∧
      ∀ (m : ℕ) (T : Type) [Fintype T] (z : (Fin m → X g n 16) → T) (ρ : T → Fin m → Y),
        Canon (batch move) (read obs) (2^m) z ρ → (m:ℝ) * (n+2) * log 2 ≤ log (Fintype.card T) := by
  let a : Word 1 := fun _ => true
  let g : Gate 1 := fun i _ => i 0
  have hg : gain g = 1/2 := by
    have h (i : Word 1) : (active (g i)).card = if i = a then 1 else 0 := by
      by_cases he : i = a
      · subst i; simp [g,a,active]
      · have h0 : i 0 ≠ true := fun e => he (funext fun k => by fin_cases k; exact e)
        have eq : active (g i) = ∅ := by ext; simp [active,g,h0]
        simp [eq,he]
    simp [gain,mean,h,Word,Fintype.card_fun]
  refine ⟨g,by simp [Y,Word,Fintype.card_fun],?_,by simp [Act,Word,Fintype.card_fun],
    fun y => ⟨rep g y,obs_rep _⟩,history_small _ _ _,fun _ _ _ _ _ ht => small_lower ht hg⟩
  have h (i : Word 1) : 2^(active (g i)).card = 1 + (if i = a then 1 else 0 : ℕ) := by
    by_cases he : i = a
    · subst i; simp [g,a,active]
    · have h0 : i 0 ≠ true := fun e => he (funext fun k => by fin_cases k; exact e)
      have eq : active (g i) = ∅ := by ext; simp [active,g,h0]
      simp [eq,he]
  simp only [S,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma,Label,
    Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,h,sum_add_distrib]
  simp [Word,Fintype.card_fun]
#print axioms one_bit
end FDBlock.Letter.Mini
