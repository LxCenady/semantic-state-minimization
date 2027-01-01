import World
noncomputable section
open Finset Real FDRelation
namespace FDBlock.Letter
variable {b n l m : ℕ} {g : Gate b}
abbrev Data (n l m b : ℕ) := Pos n l → Many m b

def roots (g : Gate b) (x : Data n l m b) (t : ℕ) : Fin m → World g n l := fun k =>
  .inl fun p =>
    let a := x (⟨(p.1.val+t)%(n+1),Nat.mod_lt _ (by omega)⟩,p.2) k
    (a.1,priv a)
def centers (g : Gate b) (x : Many m b) : Fin m → World g n l := fun k =>
  .inr (.inl (mid g (x k)))
def ask (p : Pos n l) (j : Fin m → Word b) : Fin m → Act b l :=
  fun k => some (some (p.2,j k))

lemma rotate (x : Data n l m b) (t : ℕ) :
    batch step (roots g x t) (fun _ => none) = roots g x (t+1) := by
  funext k
  simp only [batch,roots,step]
  apply congrArg Sum.inl
  funext p
  simp only [shift, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]

lemma probe (x : Data n l m b) (p : Pos n l) :
    batch step (roots g x p.1.val) (ask p (publicBits (x p))) =
      centers (n := n) (l := l) g (x p) := by
  funext k
  rcases p with ⟨i,c⟩
  simp only [batch,roots,ask,publicBits,step,centers,Fin.val_zero,Nat.zero_add,
    Nat.mod_eq_of_lt i.isLt,Fin.eta]
  rfl

def eligible : World g n l → Prop
  | .inr (.inr _) => False
  | _ => True

/-- D consists of one initial state and exactly n rotation messages,
whether or not any column is ever queried. -/
theorem transcript_bound {S : Type} [Fintype S] {z : (Fin m → World g n l) → S}
    (row : S → (Fin m → Act b l) → Msg m b → S)
    (msg : (Fin m → World g n l) → (Fin m → Act b l) → Msg m b)
    (he : ∀ x a, (∀ k, eligible (x k)) → z (batch step x a) = row (z x) a (msg x a))
    (hom : ∀ x y : Many m b, z (centers g x) = z (centers g y) → groups x = groups y)
    (sep : ∀ x y : Many m b, z (batch step (centers g x) (fun _ => some none)) =
      z (batch step (centers g y) (fun _ => some none)) →
      ∀ i, (value g (x i)).2 = (value g (y i)).2) :
    ((n : ℝ)+1) * l * m * gain g * log 2 / 4 ≤
      log (Fintype.card S) + n * (m * (b * log 2)) := by
  classical
  letI : Nonempty S := ⟨z (fun _ => .inr (.inr (fun _ => 0)))⟩
  let rot : Fin m → Act b l := fun _ => none
  let rev : Fin m → Act b l := fun _ => some none
  let mid' := centers (n := n) (l := l) (m := m) g
  let code (x) := z (mid' x)
  let d (x : Data n l m b) : S × (Fin n → Msg m b) :=
    (z (roots g x 0),fun i => msg (roots g x i.val) rot)
  let e (x : Data n l m b) (p : Pos n l) :=
    msg (roots g x p.1.val) (ask p (publicBits (x p)))
  let r (x) := msg (mid' x) rev
  have st (x y) (h : d x = d y) (t : ℕ) (ht : t ≤ n) :
      z (roots g x t) = z (roots g y t) := by
    induction t with
    | zero => exact congrArg Prod.fst h
    | succ t ih =>
      have ee : msg (roots g x t) rot = msg (roots g y t) rot :=
        congrFun (congrArg Prod.snd h) ⟨t,ht⟩
      rw [← rotate,← rotate,he (roots g x t) rot (fun _ => trivial),he (roots g y t) rot (fun _ => trivial),ee,ih (by omega)]
  have fix (x y) (h : mids g x = mids g y) : code x = code y := by
    apply congrArg z
    funext i
    exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (congrFun h i)))
  have obs (x y) (h : code x = code y) : groups x = groups y := hom x y h
  have reveal (x y) (h : code x = code y) (h' : r x = r y) : mids g x = mids g y := by
    have hs : z (batch step (mid' x) rev) = z (batch step (mid' y) rev) := by
      unfold r at h'
      unfold code at h
      rw [he (mid' x) rev (fun _ => trivial),he (mid' y) rev (fun _ => trivial),h,h']
    exact funext fun i => Prod.ext (congrFun (obs x y h) i)
      (sep x y hs i)
  have upd (x y) (h : d x = d y) (p : Pos n l)
      (hj : publicBits (x p) = publicBits (y p)) (h' : e x p = e y p) :
      code (x p) = code (y p) := by
    unfold code mid'
    unfold e at h'
    rw [← probe x p,← probe y p,he (roots g x p.1.val) _ (fun _ => trivial),he (roots g y p.1.val) _ (fun _ => trivial),h',hj,st x y h p.1.val (by omega)]
  have hh := probes g code d e r fix obs reveal upd
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_pow] at hh
  simpa only [Msg,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow] using hh

theorem canonical_lower {S : Type} [Fintype S] {z : (Fin m → World g n l) → S}
    {ρ : S → (Fin m → Out b)} (H : Canon (batch step) (read see) ((2^b)^m) z ρ) :
    ((n : ℝ)+1) * l * m * gain g * log 2 / 4 ≤
      log (Fintype.card S) + n * (m * (b * log 2)) := by
  classical
  choose row hr using H.2.2
  have own (x) (a) : ∃ i, z (batch step x a) = row (z x) a i := hr (z x) a x rfl
  choose msg he using own
  have visible (x y) (h : z x = z y) : read see x = read see y :=
    (H.2.1 (z y) x h).symm.trans (H.2.1 (z y) y rfl)
  refine transcript_bound (z := z) row msg (fun x a _ => he x a) ?_ ?_
  · exact fun _ _ h => funext fun i => Sum.inl.inj (Sum.inr.inj (congrFun (visible _ _ h) i))
  · exact fun _ _ h i => Sum.inr.inj (Sum.inr.inj (congrFun (visible _ _ h) i))

#print axioms canonical_lower
end FDBlock.Letter
