import Cover

/-! Binary separation for every h = n + 1. The alphabet is fixed.
All ordered pairs of distinct letters are actions, in both orders. -/
namespace Split
open FDRelation Finset

abbrev B := Fin 2
abbrev L := B × B × B
abbrev W (n : ℕ) := Fin (n+1) → L
abbrev X (n : ℕ) := W n ⊕ Fin 4
inductive Act where
  | rot
  | test (j : Bool) (u v : L) (diff : u ≠ v)
  | showC
variable {n : ℕ} {S : Type}

def root (x : W n) : X n := .inl x
def c (n : ℕ) (i : Fin 4) : X n := .inr i
def o : X n → Fin 3
  | .inl _ => 0
  | .inr i => if i = 3 then 2 else 1
def rot (x : W n) : W n := fun i => x ⟨(i.val+1)%(n+1), Nat.mod_lt _ (by omega)⟩
def lo (j : Bool) : Fin 4 := if j then 1 else 0
def hi (j : Bool) : Fin 4 := if j then 2 else 1
def f : X n → Act → X n
  | .inl x, .rot => root (rot x)
  | .inl x, .test j u v _ => c n (if x 0 = u then lo j else if x 0 = v then hi j else 3)
  | .inr i, .showC => ![root (fun _ => (0,0,0)), c n 0, c n 3, c n 3] i
  | x, _ => x

def Fixed (z : X n → S) (r : S → Fin 3) :=
  Covered f o r 2 (fun s x => z x = s)

lemma two {T : Type} (g : B → T) (i j k : B) :
    g i = g j ∨ g i = g k ∨ g j = g k := by
  have : i = j ∨ i = k ∨ j = k := by revert i j k; decide
  rcases this with h|h|h <;> simp [h]

lemma collision {C : S → X n → Prop} {r : S → Fin 3} (h : Covered f o r 2 C)
    {s : S} {x y w : X n} (hx : C s x) (hy : C s y) (hw : C s w) (a : Act) :
    ∃ i j k, C i (f x a) ∧ C j (f y a) ∧ C k (f w a) ∧ (i = j ∨ i = k ∨ j = k) := by
  obtain ⟨d,hd⟩ := h.2.2 s a
  obtain ⟨i,hi⟩ := hd x hx
  obtain ⟨j,hj⟩ := hd y hy
  obtain ⟨k,hk⟩ := hd w hw
  exact ⟨_,_,_,hi,hj,hk,two d i j k⟩

lemma center {C : S → X n → Prop} {r : S → Fin 3} (h : Covered f o r 2 C)
    (z : X n → S) (hz : ∀ x, C (z x) x) :
    ∃ j, z (c n (lo j)) ≠ z (c n (hi j)) := by
  by_contra! hall
  have e : z (c n 0) = z (c n 1) := hall false
  have d : z (c n 1) = z (c n 2) := hall true
  obtain ⟨i,j,k,hi',hj,hk,eq⟩ := collision h (hz (c n 0))
    (show C (z (c n 0)) (c n 1) by rw [e]; apply hz)
    (show C (z (c n 0)) (c n 2) by rw [e,d]; apply hz) .showC
  have ei : r i = 0 := h.2.1 _ _ hi'
  have ej : r j = 1 := h.2.1 _ _ hj
  have ek : r k = 2 := h.2.1 _ _ hk
  rcases eq with eq|eq|eq <;> subst_vars <;> omega

lemma count [Fintype S] [DecidableEq S] {C : S → X n → Prop} {r : S → Fin 3}
    (h : Covered f o r 2 C) (z : X n → S) (hz : ∀ x, C (z x) x) :
    (univ.image (fun x : W n => z (root x))).card + 3 ≤ Fintype.card S := by
  obtain ⟨j,ne⟩ := center h z hz
  let U := univ.image (fun x : W n => z (root x))
  have h0 (i : S) (hi' : i ∈ U) : r i = 0 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi'
    exact h.2.1 _ _ (hz _)
  have h1 : r (z (c n (lo j))) = 1 := by
    rw [h.2.1 _ _ (hz _)]; cases j <;> rfl
  have h2 : r (z (c n (hi j))) = 1 := by
    rw [h.2.1 _ _ (hz _)]; cases j <;> rfl
  have h3 : r (z (c n 3)) = 2 := h.2.1 _ _ (hz _)
  let i := z (c n (lo j))
  let k := z (c n (hi j))
  let l := z (c n 3)
  have ii : i ∉ U := fun hi' => (by decide : (1 : Fin 3) ≠ 0) (h1.symm.trans (h0 _ hi'))
  have kk : k ∉ insert i U := by
    simp only [mem_insert,not_or]
    exact ⟨Ne.symm ne,fun hk => (by decide : (1 : Fin 3) ≠ 0) (h2.symm.trans (h0 _ hk))⟩
  have ll : l ∉ insert k (insert i U) := by
    have nd : (2 : Fin 3) ≠ 1 := by decide
    simp only [mem_insert,not_or]
    exact ⟨fun e => nd (h3.symm.trans ((congrArg r e).trans h2)),
           fun e => nd (h3.symm.trans ((congrArg r e).trans h1)),
           fun hl => (by decide : (2 : Fin 3) ≠ 0) (h3.symm.trans (h0 _ hl))⟩
  have h' := card_le_univ (insert l (insert k (insert i U)))
  rw [card_insert_of_not_mem ll,card_insert_of_not_mem kk,card_insert_of_not_mem ii] at h'
  exact h'

theorem hist_lower [Fintype S] {r : S → Fin 3} (h : Realizable (@f n) o r 2) :
    4 ≤ Fintype.card S := by
  classical
  obtain ⟨C,hc⟩ := (cover_iff _ _ _).mp h
  choose z hz using hc.1
  have p := count hc z hz
  have pos : 0 < (univ.image (fun x : W n => z (root x))).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (fun _ => (0,0,0)))⟩
  omega

lemma heads {z : X n → S} {r : S → Fin 3} (h : Fixed z r) (x y w : W n)
    (e : z (root x) = z (root y)) (d : z (root x) = z (root w)) :
    x 0 = y 0 ∨ x 0 = w 0 ∨ y 0 = w 0 := by
  by_contra! bad
  obtain ⟨j,hj⟩ := center h z fun _ => rfl
  obtain ⟨a,b,c',ha,hb,hc,hc'⟩ := collision h
    (s := z (root x)) (x := root x) (y := root y) (w := root w)
    rfl e.symm d.symm (.test j (x 0) (y 0) bad.1)
  have u : z (c n (lo j)) = a := by simpa [root,f] using ha
  have v : z (c n (hi j)) = b := by simpa [root,f,Ne.symm bad.1] using hb
  have t : z (c n 3) = c' := by simpa [root,f,Ne.symm bad.2.1,Ne.symm bad.2.2] using hc
  have h1 : r a = 1 := by rw [← u,h.2.1 _ _ rfl]; cases j <;> rfl
  have h2 : r b = 1 := by rw [← v,h.2.1 _ _ rfl]; cases j <;> rfl
  have h3 : r c' = 2 := h.2.1 _ _ t
  rcases hc' with eq|eq|eq
  · exact hj (u.trans (eq.trans v.symm))
  · rw [eq] at h1; omega
  · rw [eq] at h2; omega

lemma tag {z : X n → S} {r : S → Fin 3} (h : Fixed z r) :
    ∃ b : W n → B, ∀ x y, z (root x) = z (root y) → b x = b y → x 0 = y 0 := by
  classical
  have pick (s : S) : ∃ w : W n, ∀ x, z (root x) = s → z (root w) = s := by
    by_cases hx : ∃ x, z (root x) = s
    · obtain ⟨x,e⟩ := hx; exact ⟨x,fun _ _ => e⟩
    · exact ⟨fun _ => (0,0,0),fun x e => (hx ⟨x,e⟩).elim⟩
  choose w hw using pick
  refine ⟨fun x => if x 0 = w (z (root x)) 0 then 0 else 1,?_⟩
  intro x y e he
  dsimp only at he
  rw [← e] at he
  have cases' := heads h x y (w (z (root x))) e (hw _ x rfl).symm
  rcases cases' with a|a|a
  · exact a
  · rw [if_pos a] at he
    by_cases b : y 0 = w (z (root x)) 0
    · exact a.trans b.symm
    · rw [if_neg b] at he; contradiction
  · rw [if_pos a] at he
    by_cases b : x 0 = w (z (root x)) 0
    · exact b.trans a.symm
    · rw [if_neg b] at he; contradiction

lemma read_rot (x : W n) (k : ℕ) :
    ((@rot n)^[k] x) 0 = x ⟨k%(n+1), Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih]
    simp only [rot,Nat.mod_add_mod]

theorem fixed_lower [Fintype S] {z : X n → S} {r : S → Fin 3} (h : Fixed z r) :
    2^(n+2) + 3 ≤ Fintype.card S := by
  classical
  let p := fun x : W n => z (root x)
  let U := univ.image p
  obtain ⟨d,hd⟩ : ∃ d : S → B → S, ∀ x : W n, ∃ i, p (rot x) = d (p x) i := by
    have rows (s : S) := h.2.2 s .rot
    choose d hd using rows
    exact ⟨d,fun x => hd (p x) (root x) rfl⟩
  choose e he using hd
  obtain ⟨b,hb⟩ := tag h
  let pack (x : W n) : ↥U × (Fin (n+1) → B) × (Fin n → B) :=
    (⟨p x,mem_image_of_mem _ (mem_univ _)⟩,
        fun i => b ((@rot n)^[i.val] x), fun i => e ((@rot n)^[i.val] x))
  have hi : Function.Injective pack := by
    intro x y eq
    have init : p x = p y := congrArg (fun a => a.1.val) eq
    have tagEq (i : Fin (n+1)) : b ((@rot n)^[i.val] x) = b ((@rot n)^[i.val] y) :=
      congrArg (fun a => a.2.1 i) eq
    have edgeEq (i : Fin n) : e ((@rot n)^[i.val] x) = e ((@rot n)^[i.val] y) :=
      congrArg (fun a => a.2.2 i) eq
    have same (k : ℕ) (hk : k ≤ n) : p ((@rot n)^[k] x) = p ((@rot n)^[k] y) := by
      induction k with
      | zero => exact init
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',he,he,ih (by omega)]
        exact congrArg _ (edgeEq ⟨k,hk⟩)
    funext i
    have eq' := hb _ _ (same i.val (by omega)) (tagEq i)
    simpa only [read_rot,Nat.mod_eq_of_lt i.isLt,Fin.eta] using eq'
  have hh := Fintype.card_le_of_injective pack hi
  have hp : 8^(n+1) ≤ U.card * (2^(n+1) * 2^n) := by
    simpa only [W,L,B,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
      using hh
  have sub : 2^(n+2) ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(n+1) * 2^n by positivity)
    rw [← pow_add,← pow_add,show n+2+(n+1+n) = 3*(n+1) by omega, pow_mul]
    rw [← pow_add] at hp
    exact hp
  exact le_trans (Nat.add_le_add_right sub 3) (count h z (fun _ => rfl))

#print axioms hist_lower
#print axioms fixed_lower
end Split
