import Greedy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Local selector reads. Parameters n,q,m,t are alphabet cardinalities, not bits.
There are K independent banks. After seeing the whole database the installer
keeps one of t labels. Only then is bank i requested. The sender sees the label,
i, this bank's selector and at most r pages chosen before seeing the selector.
The recipient sees only i, label and one of m messages. All data are arbitrary.
-/
namespace E82.Selector
open Finset
noncomputable section
variable {K n q m r t : ℕ}

abbrev Pair (n q : ℕ) := Fin n × Fin q
abbrev Track (K n q : ℕ) := Fin K → Pair n q
abbrev DB (K n q : ℕ) := Fin K → Fin n × (Fin n → Fin q)

def evalDB (x : DB K n q) : Track K n q :=
  fun i => ((x i).1, (x i).2 (x i).1)

def masked [NeZero q] (p : Finset (Fin n)) (v : Fin n → Fin q) : Fin n → Fin q :=
  fun d => if d ∈ p then v d else 0

def Pre (K n q m r t : ℕ) [NeZero q] : Prop :=
  ∃ (install : DB K n q → Fin t)
    (pages : Fin t → Fin K → Finset (Fin n))
    (send : Fin t → Fin K → Fin n → (Fin n → Fin q) → Fin m)
    (out : Fin t → Fin K → Fin m → Fin q),
    (∀ c i, (pages c i).card ≤ r) ∧
    ∀ x i, let c := install x
           out c i (send c i (x i).1 (masked (pages c i) (x i).2)) = (evalDB x i).2

structure Cell (n q m : ℕ) where
  pages : Finset (Fin n)
  out : Fin m → Fin q
  fallback : Fin n → Fin m

def region (e : Cell n q m) : Finset (Pair n q) :=
  (e.pages ×ˢ (univ.image e.out)) ∪
    (e.pagesᶜ.image fun a => (a, e.out (e.fallback a)))

theorem in_region (e : Cell n q m) (a : Fin n) (y : Fin q) :
    (a,y) ∈ region e ↔
      if a ∈ e.pages then ∃ u, e.out u = y else e.out (e.fallback a) = y := by
  by_cases h : a ∈ e.pages <;> simp [region, h]

def Cover (K n q m r t : ℕ) : Prop :=
  ∃ E : Fin t → Fin K → Cell n q m,
    (∀ c i, (E c i).pages.card ≤ r) ∧
    ∀ z : Track K n q, ∃ c, ∀ i, z i ∈ region (E c i)

def sparse [NeZero q] (z : Track K n q) : DB K n q :=
  fun i => ((z i).1, fun d => if d = (z i).1 then (z i).2 else 0)

theorem to_cover [NeZero q] (h : Pre K n q m r t) : Cover K n q m r t := by
  obtain ⟨install, p, enc, dec, fee, ok⟩ := h
  refine ⟨fun c i => ⟨p c i, dec c i, fun a => enc c i a (fun _ => 0)⟩, fee, ?_⟩
  intro z
  let c := install (sparse z)
  refine ⟨c, fun i => ?_⟩
  have eq := ok (sparse z) i
  change dec c i (enc c i (z i).1 (masked (p c i) ((sparse z i).2))) = _
    at eq
  have val : (evalDB (sparse z) i).2 = (z i).2 := by simp [evalDB, sparse]
  rw [val] at eq
  change ((z i).1,(z i).2) ∈ region (Cell.mk (p c i) (dec c i)
    (fun a => enc c i a (fun _ => 0)))
  rw [in_region]
  dsimp only
  by_cases hit : (z i).1 ∈ p c i
  · rw [if_pos hit]
    exact ⟨_, eq⟩
  · rw [if_neg hit]
    have miss : masked (p c i) (sparse z i).2 = fun _ => 0 := by
      funext a
      by_cases e : a = (z i).1
      · subst a; simp [masked, hit]
      · simp [masked, sparse, e]
    rw [miss] at eq
    exact eq

def reply [NeZero m] (e : Cell n q m) (a : Fin n) (v : Fin n → Fin q) : Fin m :=
  if a ∈ e.pages then
    if h : ∃ u, e.out u = v a then h.choose else 0
  else e.fallback a

theorem reply_ok [NeZero q] [NeZero m] (e : Cell n q m) (a : Fin n) (v : Fin n → Fin q)
    (y : (a,v a) ∈ region e) : e.out (reply e a (masked e.pages v)) = v a := by
  rw [in_region] at y
  by_cases h : a ∈ e.pages
  · rw [if_pos h] at y
    have aeq : masked e.pages v a = v a := by simp [masked,h]
    unfold reply
    rw [if_pos h]
    simp only [aeq, dif_pos y]
    exact y.choose_spec
  · rw [if_neg h] at y
    simpa [reply,h] using y

theorem pre_iff [NeZero q] [NeZero m] : Pre K n q m r t ↔ Cover K n q m r t := by
  refine ⟨to_cover, ?_⟩
  rintro ⟨E,fee,h⟩
  choose cache spec using h
  refine ⟨fun x => cache (evalDB x), fun c i => (E c i).pages,
    fun c i => reply (E c i), fun c i => (E c i).out, fee, ?_⟩
  intro x i
  exact reply_ok (E _ i) (x i).1 (x i).2 (spec (evalDB x) i)

theorem card_region (e : Cell n q m) :
    (region e).card = e.pages.card * (univ.image e.out).card + (n - e.pages.card) := by
  have h : Disjoint (e.pages ×ˢ (univ.image e.out))
      (e.pagesᶜ.image fun a => (a, e.out (e.fallback a))) := by
    apply disjoint_left.mpr
    intro z h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h2
    exact (mem_compl.mp ha) (mem_product.mp h1).1
  unfold region
  rw [card_union_of_disjoint h, card_product, card_image_of_injective _
    (show Function.Injective (fun a => (a,e.out (e.fallback a))) from
      fun _ _ eq => congrArg Prod.fst eq), card_compl,Fintype.card_fin]

theorem cell_bound [NeZero m] (e : Cell n q m) (hp : e.pages.card ≤ r) (hr : r ≤ n) :
    (region e).card ≤ r * m + (n - r) := by
  rw [card_region]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have upper : (univ.image e.out).card ≤ m := card_image_le.trans_eq (card_fin _)
  have aux := Nat.mul_le_mul_right (m-1) hp
  rw [Nat.mul_sub, Nat.mul_sub] at aux
  have m1 := Nat.mul_le_mul_left e.pages.card hm
  have m2 := Nat.mul_le_mul_left r hm
  have m3 := Nat.mul_le_mul_left e.pages.card upper
  simp only [Nat.mul_one] at aux m1 m2
  omega

theorem card_track (K n q : ℕ) : Fintype.card (Track K n q) = (n*q)^K := by
  simp only [Track, Pair, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]

theorem pre_lower [NeZero q] [NeZero m] (hr : r ≤ n) (h : Pre K n q m r t) :
    (n*q)^K ≤ t * (r*m+(n-r))^K := by
  obtain ⟨E,fee,ok⟩ := to_cover h
  let boxes := fun c => Fintype.piFinset fun i => region (E c i)
  have sub : (univ : Finset (Track K n q)) ⊆ univ.biUnion boxes := by
    intro z _
    obtain ⟨c,hc⟩ := ok z
    exact mem_biUnion.mpr ⟨c,mem_univ _,Fintype.mem_piFinset.mpr hc⟩
  rw [← card_track, ← card_univ]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _c : Fin t, (r*m+(n-r))^K := by
      apply sum_le_sum
      intro c _
      dsimp only [boxes]
      rw [Fintype.card_piFinset]
      refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => cell_bound (E c i) (fee c i) hr)).trans_eq ?_
      simp
    _ = _ := by simp


def shift [NeZero n] [NeZero q] (e : Cell n q m) (d : Pair n q) : Cell n q m where
  pages := e.pages.image (fun j => j + d.1)
  out := fun u => e.out u + d.2
  fallback := fun a => e.fallback (a-d.1)

theorem shift_region [NeZero n] [NeZero q] (e : Cell n q m) (d z : Pair n q)
    (h : z - d ∈ region e) : z ∈ region (shift e d) := by
  rcases z with ⟨a,y⟩
  change (a-d.1,y-d.2) ∈ region e at h
  rw [in_region] at h ⊢
  have eq : a ∈ (shift e d).pages ↔ a-d.1 ∈ e.pages := by
    change a ∈ e.pages.image (fun j => j + d.1) ↔ _
    constructor
    · intro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      rwa [add_sub_cancel_right]
    · intro ha
      exact mem_image.mpr ⟨a-d.1,ha,sub_add_cancel _ _⟩
  rw [if_congr eq rfl rfl]
  by_cases ha : a - d.1 ∈ e.pages
  · rw [if_pos ha] at h ⊢
    obtain ⟨u,h⟩ := h
    exact ⟨u, eq_sub_iff_add_eq.mp h⟩
  · rw [if_neg ha] at h ⊢
    exact eq_sub_iff_add_eq.mp h

theorem full_cell [NeZero m] (hr : r ≤ n) (hm : m ≤ q) :
    ∃ e : Cell n q m, e.pages.card = r ∧ (region e).card = r*m+(n-r) := by
  have injA : Function.Injective (Fin.castLE hr) :=
    fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
  have injV : Function.Injective (Fin.castLE hm) :=
    fun _ _ h => Fin.ext (congrArg (@Fin.val q) h)
  let e : Cell n q m := ⟨univ.image (Fin.castLE hr), Fin.castLE hm, fun _ => 0⟩
  have hA : e.pages.card = r :=
    (card_image_of_injective _ injA).trans (card_fin r)
  have hV : (univ.image e.out).card = m :=
    (card_image_of_injective _ injV).trans (card_fin m)
  exact ⟨e,hA,by rw [card_region, hA,hV]⟩

/-- The lower volume bound loses at most a factor of k in the NUMBER of
labels, hence log₂ k additional bits, with k linear in the number of banks. -/
theorem pre_upper [NeZero n] [NeZero q] [NeZero m]
    (hr : r ≤ n) (hm : m ≤ q) {k : ℕ} (cost : (n*q)^K ≤ t*(r*m+(n-r))^K)
    (lt : (n*q)^K < 2^k) : Pre K n q m r (t*k) := by
  obtain ⟨e,hp,he⟩ := full_cell hr hm
  let F : Finset (Track K n q) := Fintype.piFinset fun _ : Fin K => region e
  have vol : F.card = (r*m+(n-r))^K := by
    dsimp only [F]
    rw [Fintype.card_piFinset]
    simp only [he, prod_const,card_univ,Fintype.card_fin]
  rw [← card_track, ← vol] at cost
  rw [← card_track] at lt
  obtain ⟨D,small,cov⟩ := E82.Greedy.greedy_cover F t k cost lt
  have size : Fintype.card (↥D) ≤ Fintype.card (Fin (t*k)) := by
    rwa [Fintype.card_coe,Fintype.card_fin]
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le size
  let data := Function.extend label Subtype.val (fun _ => (0 : Track K n q))
  refine pre_iff.mpr ⟨fun c i => shift e (data c i), ?_, ?_⟩
  · intro c i
    exact (card_image_le.trans_eq hp)
  · intro z
    obtain ⟨d,hd,hz⟩ := cov z
    refine ⟨label ⟨d,hd⟩, ?_⟩
    have s : data (label ⟨d,hd⟩) = d := label.injective.extend_apply _ _ _
    intro i
    dsimp only
    rw [s]
    exact shift_region _ _ _ (Fintype.mem_piFinset.mp hz i)

end
end E82.Selector
#print axioms E82.Selector.in_region
#print axioms E82.Selector.to_cover
#print axioms E82.Selector.reply_ok
#print axioms E82.Selector.pre_iff
#print axioms E82.Selector.card_region
#print axioms E82.Selector.cell_bound
#print axioms E82.Selector.card_track
#print axioms E82.Selector.pre_lower
#print axioms E82.Selector.shift_region
#print axioms E82.Selector.full_cell
#print axioms E82.Selector.pre_upper
