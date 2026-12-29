import OrderedWorkloadThresholds
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Sublists

/-! An image criterion for monotone sampling with replacement.
The same signature may label several different bands. -/
namespace SSM.OrderedWorkload.Runs
open List

variable {A : Type} [DecidableEq A] {r n : ℕ}

/-- Collapse maximal adjacent runs, retaining all nonadjacent repeats. -/
def compress : List A → List A
  | [] => []
  | a :: w => if w.head? = some a then compress w else a :: compress w

theorem head_compress (w : List A) : (compress w).head? = w.head? := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [compress]
    split
    · rename_i h
      exact ih.trans h
    · rfl

theorem compress_sublist (w : List A) : compress w <+ w := by
  induction w with
  | nil => exact Sublist.refl _
  | cons a w ih =>
    rw [compress]
    split
    · exact ih.cons a
    · exact ih.cons₂ a

theorem compressed (w : List A) : (compress w).Chain' (· ≠ ·) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    rw [compress]
    split
    · exact ih
    · rename_i h
      rw [List.chain'_cons',head_compress]
      exact ⟨fun y hy eq => h (eq.symm ▸ hy),ih⟩

omit [DecidableEq A] in
theorem strict_of_reduced (f : Fin r → A) (ys : List (Fin r))
    (sorted : ys.Sorted (· ≤ ·)) (reduced : (ys.map f).Chain' (· ≠ ·)) :
    ys.Sorted (· < ·) := by
  rw [List.Sorted,← List.chain'_iff_pairwise]
  induction ys with
  | nil => trivial
  | cons a ys ih =>
    cases ys with
    | nil => simp
    | cons b zs =>
      rw [map_cons,map_cons,List.chain'_cons] at reduced
      rw [List.chain'_cons]
      obtain ⟨le,tail⟩ := List.sorted_cons.mp sorted
      exact ⟨lt_of_le_of_ne (le b mem_cons_self) (fun e => reduced.1 (congrArg f e)),
        ih tail reduced.2⟩

theorem sorted_range (r : ℕ) : (finRange r).Sorted (· < ·) := by
  rw [← List.ofFn_id,List.sorted_lt_ofFn_iff]
  exact strictMono_id

theorem compress_sample (f : Fin r → A) (xs : List (Fin r))
    (sorted : xs.Sorted (· ≤ ·)) : compress (xs.map f) <+ List.ofFn f := by
  obtain ⟨ys,sub,e⟩ := List.sublist_map_iff.mp (compress_sublist (xs.map f))
  have hr := compressed (xs.map f)
  rw [e] at hr ⊢
  have strict := strict_of_reduced f ys (sorted.sublist sub) hr
  have sub' := List.sublist_of_subperm_of_sorted
    (strict.nodup.subperm (fun a _ => List.mem_finRange a)) strict (sorted_range r)
  simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_id] using sub'.map f

/-- Expand a witness for the compressed word by repeating its chosen indices. -/
theorem expand_sample (f : Fin r → A) (w : List A) (ys : List (Fin r))
    (sorted : ys.Sorted (· ≤ ·)) (e : ys.map f = compress w) :
    ∃ xs : List (Fin r), xs.Sorted (· ≤ ·) ∧ xs.map f = w ∧ xs ⊆ ys := by
  induction w generalizing ys with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons a w ih =>
    rw [compress] at e
    split at e
    · rename_i h
      obtain ⟨xs,s,ex,sub⟩ := ih ys sorted e
      subst w
      cases xs with
      | nil => contradiction
      | cons b xs =>
        have hb : f b = a := Option.some.inj h
        refine ⟨b::b::xs,List.sorted_cons.mpr ⟨?_,s⟩,by simp [hb],?_⟩
        · intro c hc
          rcases mem_cons.mp hc with rfl|hc
          · exact le_rfl
          · exact (List.sorted_cons.mp s).1 _ hc
        · intro c hc
          exact sub (by simpa using hc)
    · obtain ⟨b,zs,rfl,hb,ez⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨le,sz⟩ := List.sorted_cons.mp sorted
      obtain ⟨xs,s,ex,sub⟩ := ih zs sz ez
      exact ⟨b::xs,List.sorted_cons.mpr ⟨fun c hc => le c (sub hc),s⟩,
        by rw [map_cons,hb,ex],List.cons_subset_cons b sub⟩

theorem sample_iff (f : Fin r → A) (w : List A) :
    (∃ xs : List (Fin r), xs.Sorted (· ≤ ·) ∧ xs.map f = w) ↔
    compress w <+ List.ofFn f := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact compress_sample f xs h
  · intro h
    have hm : compress w <+ (List.finRange r).map f := by
      simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_id] using h
    obtain ⟨ys,sub,e⟩ := List.sublist_map_iff.mp hm
    obtain ⟨xs,s,eq,_⟩ := expand_sample f w ys ((sorted_range r).le_of_lt.sublist sub) e.symm
    exact ⟨xs,s,eq⟩

theorem image_iff (f : Fin r → A) (w : List A) :
    (∃ i : Fin n → Fin r, Monotone i ∧ List.ofFn (f ∘ i) = w) ↔
      w.length = n ∧ compress w <+ List.ofFn f := by
  rw [← sample_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨List.length_ofFn, List.ofFn i, h.ofFn_sorted,List.map_ofFn i f⟩
  · rintro ⟨len,ys,s,rfl⟩
    rw [List.length_map] at len
    subst n
    exact ⟨ys.get,s.get_mono,by rw [← List.map_ofFn,List.ofFn_get]⟩

variable {K V : Type} [LinearOrder V] {m : ℕ}

/-- Actual unary tests, together with their factorization through nonempty ordered bands. -/
structure Workload (V : Type) [LinearOrder V] (r m : ℕ) where
  pass : V → Fin m → Bool
  band : V → Fin r
  mono : Monotone band
  onto : Function.Surjective band
  signature : Fin r → Fin m → Bool
  factor : ∀ v, pass v = signature (band v)

namespace Workload
variable (q : Workload V r m) (key : Fin n → K)

def word (x : Snapshot V n) : List (Fin m → Bool) := List.ofFn (q.pass ∘ x.val)

def answer (x : Snapshot V n) (i : Fin m) : List K :=
  ((List.finRange n).filter (fun j => q.pass (x.val j) i)).map key

def Same (x y : Snapshot V n) : Prop := ∀ qs : List (Fin m),
  qs.map (q.answer key x) = qs.map (q.answer key y)

theorem answer_mem (inj : Function.Injective key) (x : Snapshot V n) (i : Fin m) (j : Fin n) :
    key j ∈ q.answer key x i ↔ q.pass (x.val j) i = true := by
  simp [answer,inj.eq_iff]

theorem same_iff_word (inj : Function.Injective key) (x y : Snapshot V n) :
    q.Same key x y ↔ q.word x = q.word y := by
  rw [word,word,List.ofFn_inj]
  constructor
  · intro h
    funext j i
    have e : q.answer key x i = q.answer key y i := by simpa using h [i]
    simp only [Function.comp_apply,Bool.eq_iff_iff,← q.answer_mem key inj,e]
  · intro h qs
    apply congrArg (fun f => qs.map f)
    funext i
    unfold answer
    congr 1
    apply List.filter_congr
    exact fun j _ => congrFun (congrFun h j) i

theorem word_iff (w : List (Fin m → Bool)) :
    (∃ x : Snapshot V n, q.word x = w) ↔
      w.length = n ∧ compress w <+ List.ofFn q.signature := by
  rw [← image_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨q.band ∘ x.val,q.mono.comp x.property,
      congrArg List.ofFn (funext fun j => (q.factor (x.val j)).symm)⟩
  · rintro ⟨i,h,rfl⟩
    obtain ⟨rep,inv⟩ := q.onto.hasRightInverse
    have hr : Monotone rep := by
      intro a b hab
      rcases hab.eq_or_lt with e|l
      · exact (congrArg rep e).le
      · exact le_of_not_gt fun g => (not_le_of_gt l)
          (by simpa only [inv a,inv b] using q.mono (le_of_lt g))
    refine ⟨⟨_,hr.comp h⟩,congrArg List.ofFn ?_⟩
    funext j
    exact (q.factor (rep (i j))).trans (congrArg q.signature (inv (i j)))

end Workload
end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.image_iff
#print axioms SSM.OrderedWorkload.Runs.Workload.same_iff_word
#print axioms SSM.OrderedWorkload.Runs.Workload.word_iff
