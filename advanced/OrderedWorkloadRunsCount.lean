import OrderedWorkloadRuns
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

/-! Exact image size. A signature subsequence counts once even if it has
several embeddings into the band table. -/
namespace SSM.OrderedWorkload.Runs
open List

variable {A : Type} [DecidableEq A] [Fintype A]

def words (A : Type) [DecidableEq A] [Fintype A] (n : ℕ) : Finset (List A) :=
  (Finset.univ : Finset (Fin n → A)).image List.ofFn

theorem mem_words (w : List A) (n : ℕ) : w ∈ words A n ↔ w.length = n := by
  rw [words,Finset.mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

def fiber (n : ℕ) (u : List A) := (words A n).filter (fun w => compress w = u)

theorem mem_fiber (n : ℕ) (u w : List A) :
    w ∈ fiber n u ↔ w.length = n ∧ compress w = u := by
  rw [fiber,Finset.mem_filter,mem_words]

omit [Fintype A] in
theorem compress_nil (w : List A) : compress w = [] ↔ w = [] := by
  cases w with
  | nil => simp [compress]
  | cons a w =>
    have h := head_compress (a::w)
    constructor
    · intro e
      rw [e] at h
      contradiction
    · simp

theorem empty_fiber (n : ℕ) : fiber (n+1) ([] : List A) = ∅ := by
  ext w
  cases w <;> simp [mem_fiber,compress_nil]

theorem zero_fiber (a : A) (u : List A) : fiber 0 (a::u) = ∅ := by
  ext w
  cases w <;> simp [mem_fiber,compress]

theorem step (n : ℕ) (a : A) (u : List A) (reduced : (a::u).Chain' (· ≠ ·)) :
    fiber (n+1) (a::u) = ((fiber n (a::u)) ∪ (fiber n u)).image (List.cons a) := by
  have diff : u.head? ≠ some a := by
    intro e
    exact (List.chain'_cons'.mp reduced).1 a e rfl
  ext w
  rw [mem_fiber,Finset.mem_image]
  constructor
  · rintro ⟨hl,hc⟩
    cases w with
    | nil => simp at hl
    | cons b w =>
      have hh := head_compress (b::w)
      rw [hc] at hh
      have e : a = b := Option.some.inj hh
      subst b
      refine ⟨w,?_,rfl⟩
      rw [Finset.mem_union,mem_fiber,mem_fiber]
      rw [compress] at hc
      have len : w.length = n := Nat.succ.inj hl
      split at hc
      · exact Or.inl ⟨len,hc⟩
      · exact Or.inr ⟨len,(List.cons_inj_right a).mp hc⟩
  · rintro ⟨w,h,rfl⟩
    rw [Finset.mem_union,mem_fiber,mem_fiber] at h
    rw [List.length_cons,compress,← head_compress w]
    rcases h with ⟨len,e⟩|⟨len,e⟩
    · simp [len,e]
    · simp [len,e,diff]

theorem step_card (n : ℕ) (a : A) (u : List A) (reduced : (a::u).Chain' (· ≠ ·)) :
    (fiber (n+1) (a::u)).card = (fiber n (a::u)).card + (fiber n u).card := by
  rw [step n a u reduced,Finset.card_image_of_injective _ List.cons_injective,
    Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro w h g
  have e := ((mem_fiber _ _ _).mp h).2.symm.trans ((mem_fiber _ _ _).mp g).2
  exact Nat.succ_ne_self _ (congrArg List.length e)

theorem fiber_card (n : ℕ) (a : A) (u : List A) (reduced : (a::u).Chain' (· ≠ ·)) :
    (fiber (n+1) (a::u)).card = n.choose u.length := by
  induction n generalizing a u with
  | zero =>
    rw [step_card 0 a u reduced,zero_fiber]
    cases u with
    | nil =>
      have zero : fiber 0 ([] : List A) = {[]} := by
        ext w
        simp [mem_fiber,compress_nil]
      simp [zero]
    | cons b u => simp [zero_fiber]
  | succ n ih =>
    rw [step_card _ a u reduced,ih a u reduced]
    cases u with
    | nil => simp [empty_fiber]
    | cons b u =>
      rw [ih b u (List.chain'_cons.mp reduced).2,List.length_cons,Nat.choose_succ_succ',
        Nat.add_comm]

/-- All distinct nonempty signature subsequences with no equal neighbors. -/
def shapes (s : List A) : Finset (List A) :=
  s.sublists.toFinset.filter (fun u => u ≠ [] ∧ u.Chain' (· ≠ ·))

def D (s : List A) (t : ℕ) := ((shapes s).filter (fun u => u.length = t)).card

def reachable (s : List A) (n : ℕ) := (words A n).filter (fun w => compress w <+ s)

omit [Fintype A] in
theorem mem_shapes (s u : List A) :
    u ∈ shapes s ↔ u <+ s ∧ u ≠ [] ∧ u.Chain' (· ≠ ·) := by
  simp only [shapes,Finset.mem_filter,List.mem_toFinset,List.mem_sublists]

theorem mem_reachable (s w : List A) (n : ℕ) :
    w ∈ reachable s n ↔ w.length = n ∧ compress w <+ s := by
  rw [reachable,Finset.mem_filter,mem_words]

theorem reachable_zero (s : List A) : reachable s 0 = {[]} := by
  ext w
  cases w <;> simp [mem_reachable,compress]

theorem sum_shapes (s : List A) (n : ℕ) :
    (reachable s (n+1)).card = ∑ u ∈ shapes s, n.choose (u.length - 1) := by
  have maps : Set.MapsTo (compress (A:=A)) ↑(reachable s (n+1)) ↑(shapes s) := by
    intro w hw
    obtain ⟨hl,hs⟩ := (mem_reachable _ _ _).mp hw
    refine (mem_shapes _ _).mpr ⟨hs,?_,compressed w⟩
    intro h
    rw [(compress_nil w).mp h] at hl
    simp at hl
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hs,hne,hc⟩ := (mem_shapes _ _).mp hu
  have e : ((reachable s (n+1)).filter (fun w => compress w = u)) = fiber (n+1) u := by
    ext w
    rw [Finset.mem_filter,mem_reachable,mem_fiber]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hs⟩,h.2⟩⟩
  rw [e]
  cases u with
  | nil => contradiction
  | cons a u => exact fiber_card n a u hc

/-- Count at actual row length n, with a single empty word at n = 0. -/
def imageCount (s : List A) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k ∈ Finset.range s.length, D s (k+1) * n.choose k

theorem reachable_card (s : List A) (n : ℕ) :
    (reachable s n).card = imageCount s n := by
  cases n with
  | zero => simp [reachable_zero,imageCount]
  | succ n =>
  rw [sum_shapes,imageCount]
  have maps : ∀ u ∈ shapes s, u.length - 1 ∈ Finset.range s.length := by
    intro u hu
    obtain ⟨hs,hne,_⟩ := (mem_shapes _ _).mp hu
    have h := hs.length_le
    rw [Finset.mem_range]
    have hpos := List.length_pos_of_ne_nil hne
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun u : List A => u.length - 1) maps]
  apply Finset.sum_congr rfl
  intro k _
  have eq : (shapes s).filter (fun u => u.length - 1 = k) =
      (shapes s).filter (fun u => u.length = k+1) := by
    ext u
    rw [Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro hu
    have hpos := List.length_pos_of_ne_nil ((mem_shapes _ _).mp hu).2.1
    omega
  calc
    _ = ∑ _u ∈ (shapes s).filter (fun u => u.length - 1 = k), n.choose k := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    _ = _ := by rw [eq,Finset.sum_const,smul_eq_mul,D]

namespace Workload

variable {K V : Type} [LinearOrder V] {r m n : ℕ}
variable (q : Workload V r m) (key : Fin n → K)

abbrev Symbols (n : ℕ) := ↥(reachable (List.ofFn q.signature) n)

def symbol (x : Snapshot V n) : q.Symbols n :=
  ⟨q.word x,(mem_reachable _ _ _).mpr ((q.word_iff _).mp ⟨x,rfl⟩)⟩

theorem symbol_onto : Function.Surjective (q.symbol (n:=n)) := by
  rintro ⟨w,h⟩
  obtain ⟨x,hx⟩ := (q.word_iff w).mpr ((mem_reachable _ _ _).mp h)
  exact ⟨x,Subtype.ext hx⟩

def Represents (S : Type) : Prop :=
  ∃ (save : Snapshot V n → S) (restore : S → List (Fin m) → List (List K)),
    ∀ x queries, restore (save x) queries = queries.map (q.answer key x)

theorem represents_iff (inj : Function.Injective key) (S : Type) [Fintype S] :
    q.Represents key S ↔ imageCount (List.ofFn q.signature) n ≤ Fintype.card S := by
  obtain ⟨rep,inv⟩ := (q.symbol_onto (n:=n)).hasRightInverse
  have card : Fintype.card (q.Symbols n) = imageCount (List.ofFn q.signature) n := by
    unfold Symbols
    rw [Fintype.card_coe,reachable_card]
  rw [← card]
  constructor
  · rintro ⟨save,restore,ok⟩
    have hi : Function.Injective (save ∘ rep) := by
      intro a b eq
      have h : q.Same key (rep a) (rep b) := by
        intro queries
        rw [← ok,← ok,show save (rep a) = save (rep b) from eq]
      have e : q.symbol (rep a) = q.symbol (rep b) :=
        Subtype.ext ((q.same_iff_word key inj _ _).mp h)
      exact (inv a).symm.trans (e.trans (inv b))
    exact Fintype.card_le_of_injective _ hi
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    let out := fun a queries => List.map (q.answer key (rep a)) queries
    refine ⟨e ∘ q.symbol,Function.extend e out (fun _ _ => []),?_⟩
    intro x queries
    rw [Function.comp_apply,e.injective.extend_apply]
    exact (q.same_iff_word key inj _ _).mpr (congrArg Subtype.val (inv (q.symbol x))) queries

theorem fixed_bits_iff (inj : Function.Injective key) (k : ℕ) :
    q.Represents key (Fin k → Bool) ↔
      Nat.clog 2 (imageCount (List.ofFn q.signature) n) ≤ k := by
  rw [represents_iff _ _ inj,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.le_pow_iff_clog_le (by decide : 1 < 2)]

end Workload
end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.fiber_card
#print axioms SSM.OrderedWorkload.Runs.reachable_card
#print axioms SSM.OrderedWorkload.Runs.Workload.represents_iff
#print axioms SSM.OrderedWorkload.Runs.Workload.fixed_bits_iff
