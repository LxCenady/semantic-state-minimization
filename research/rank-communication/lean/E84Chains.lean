import E84Communication
import Mathlib.Data.Nat.Fib.Basic
open Finset
open scoped Classical
noncomputable section
namespace E84
variable {n t B : ℕ} {s : Finset (Ranking n)}

/-- Concrete prefixes as subsets of occurrence IDs. -/
def node (t : ℕ) (σ : Ranking n) := univ.filter (fun i => (σ i).val<t)

@[simp] lemma node_mem (σ : Ranking n) (i : Fin n) :
    i ∈ node t σ ↔ (σ i).val<t := by simp [node]

lemma node_mono (σ : Ranking n) {a b : ℕ} (h : a≤b) :
    node a σ ⊆ node b σ := fun _ hi => node_mem _ _ |>.mpr ((node_mem _ _|>.mp hi).trans_le h)

@[simp] lemma node_zero (σ : Ranking n) : node 0 σ = ∅ := by ext i; simp
lemma node_full (σ : Ranking n) (ht : n≤t) : node t σ = univ := by
  ext i; simp [(σ i).isLt.trans_le ht]

lemma node_card (σ : Ranking n) (ht : t≤n) : (node t σ).card=t := by
  by_cases he : t=n
  · subst t; rw [node_full σ le_rfl];simp
  let j : Fin n := ⟨t,by omega⟩
  rw [node,card_filter,Equiv.sum_comp σ (fun i => if i.val<t then 1 else 0)]
  have hu : univ.filter (fun i : Fin n => i.val<t) = Iio j := by ext i; simp [j,Fin.lt_def]
  rw [← card_filter,hu,Fin.card_Iio]

lemma node_count (s : Finset (Ranking n)) (t : ℕ) :
    (s.image (node t)).card = (s.image (answer t)).card := by
  let key := fun f : Fin n → Bool => univ.filter (fun i => f i=true)
  have hi : Function.Injective key := by
    intro f g h
    funext i
    have e : (i ∈ key f) ↔ (i ∈ key g) := h ▸ Iff.rfl
    simpa [key] using e
  have ha : node t (n:=n) = key ∘ answer t := by
    funext σ
    ext i
    simp [key,answer]
  rw [ha,← image_image,card_image_of_injective _ hi]

def Width (s : Finset (Ranking n)) (W : ℕ) :=
  ∀ t ≤ n,(s.image (node t)).card ≤ W

lemma narrow {W : ℕ} (hw : Width s W) (a : Finset (Ranking n)) (ha : a ⊆ s) : Width a W :=
  fun t ht => (card_le_card (image_mono _ ha)).trans (hw t ht)

/-- A history up to layer t of the maximal chain. -/
def steps (t : ℕ) (σ : Ranking n) (i : ℕ) := if i ≤ t then node i σ else ∅
def paths (s : Finset (Ranking n)) (t : ℕ) := s.image (steps t)
def total (s : Finset (Ranking n)) (t : ℕ) := (paths s t).card

lemma stepseq_iff {σ τ : Ranking n} :
    steps t σ=steps t τ ↔ ∀ i≤t, node i σ = node i τ := by
  constructor
  · exact fun h i hi => by simpa [steps, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i≤t
    · simp [steps,hi,h i hi]
    · simp [steps,hi]

lemma at_layer (σ : Ranking n) (t : ℕ) : steps t σ t = node t σ := by simp [steps]

def crop (t : ℕ) (u : ℕ → Finset (Fin n)) := fun i => if i≤t then u i else ∅

lemma crop_steps (σ : Ranking n) (t : ℕ) :
    crop t (steps (t+1) σ)=steps t σ := by
  funext i
  by_cases hi : i≤t
  · simp [steps,crop,hi,hi.trans (Nat.le_succ _)]
  · simp [steps,crop,hi]

lemma full_inj (hn : n ≤ t+1) : Function.Injective (steps t (n:=n)) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hh := stepseq_iff.mp he
  have h' : ∀ j ≤ t, (σ i).val < j ↔ (τ i).val < j := by
    intro j hj
    rw [← node_mem,← node_mem,hh j hj]
  rcases lt_trichotomy (σ i).val (τ i).val with h|h|h
  · exact False.elim (lt_irrefl _ ((h' (τ i).val (by have := (τ i).isLt; omega)).mp h))
  · exact h
  · exact False.elim (lt_irrefl _ ((h' (σ i).val (by have := (σ i).isLt; omega)).mpr h))

lemma common_parent {X Y U V : Finset (Fin n)}
    (he : X≠Y) (hx : X.card=t+1) (hy : Y.card=t+1) (hu : U.card=t) (hv : V.card=t)
    (hux : U⊆X) (huy : U⊆Y) (hvx : V⊆X) (hvy : V⊆Y) : U=V := by
  have hlt : (X∩Y).card < X.card := by
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨inter_subset_left,fun h => he ?_⟩
    exact eq_of_subset_of_card_le (h ▸ inter_subset_right (s₁:=X) (s₂:=Y)) (by omega)
  exact (eq_of_subset_of_card_le (subset_inter hux huy) (by omega)).trans
    (eq_of_subset_of_card_le (subset_inter hvx hvy) (by omega)).symm

end E84
