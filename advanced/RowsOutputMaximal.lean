import RowsOutputSystem

/-! For a finite dictionary menu, inclusion-maximal dictionaries are
exactly the exposed actions of the row controller. Duplicate entries in
an indexed menu cause no problem. -/
namespace SSM.Rows
noncomputable section
open scoped Classical
open Finset SSM.Exposed
variable {I A : Type} {L : ℕ}

namespace Dictionary
variable {d e : Dictionary A L}

theorem best_token {w : List A} (h : d.token w) : d.best w = w.length-1 := by
  have p : d.Parse w (w.length-1) := by simpa using Parse.push Parse.nil h
  exact le_antisymm (d.best_bound _) ((d.optimal _).2 p)

theorem parse_one {w : List A} {n : ℕ} (p : d.Parse w n) (len : 0 < w.length)
    (eq : n = w.length-1) : d.token w := by
  cases p with
  | nil => simp at len
  | @push x n t prev tok =>
    have bound := d.parse_bound prev
    have valid := (d.bounds _ tok).1
    rw [List.length_append] at eq
    have emp : x.length = 0 := by omega
    simpa [List.length_eq_zero_iff.mp emp] using tok

def Included (d e : Dictionary A L) := ∀ t, d.token t → e.token t

theorem mono (sub : d.Included e) (w : List A) : d.savings w ≤ e.savings w := by
  have transfer (x : List A) (n) (p : d.Parse x n) : e.Parse x n := by
    induction p with
    | nil => exact Parse.nil
    | push _ h ih => exact Parse.push ih (sub _ h)
  have h := (e.optimal w).2 (transfer _ _ (d.optimal w).1)
  unfold savings
  exact_mod_cast h

theorem separates {w : List A} (h : d.token w) (ne : ¬e.token w) :
    e.savings w < d.savings w := by
  have neq : e.best w ≠ w.length-1 := fun eq =>
    ne (parse_one (e.optimal w).1 (d.bounds _ h).1 eq)
  rw [savings,savings,best_token h]
  exact_mod_cast lt_of_le_of_ne (e.best_bound w) neq

end Dictionary

namespace Menu
variable (d : I → Dictionary A L)

def maximal (i : I) := ∀ j, (d i).Included (d j) → (d j).Included (d i)

variable [Fintype A] [Fintype I]

def maxima := univ.filter (maximal d)

omit [Fintype A] in
theorem mem_maxima (i : I) : i ∈ maxima d ↔ maximal d i := by simp [maxima]

omit [Fintype I] in
theorem mono_total {i j : I} (h : (d i).Included (d j)) (x : Stream A) :
    (system d).total (system d).o x i ≤ (system d).total (system d).o x j := by
  rw [total_eq]
  unfold values
  generalize rows x = xs
  induction xs with
  | nil => exact le_rfl
  | cons w xs ih => exact add_le_add (Dictionary.mono h w) ih

theorem equivalent_iff (i j : I) :
    (system d).Equivalent i j ↔ (d i).Included (d j) ∧ (d j).Included (d i) := by
  rw [System.equiv_iff]
  constructor
  · intro e
    have same (w : List A) : (d i).savings w = (d j).savings w := by
      have h := e (batchLoop d [w])
      simpa [batch_value,score] using h
    constructor <;> intro w hw <;> apply Classical.byContradiction <;> intro no
    · exact ne_of_lt (Dictionary.separates hw no) (same w).symm
    · exact ne_of_lt (Dictionary.separates hw no) (same w)
  · rintro ⟨a,b⟩ x
    exact le_antisymm (mono_total d a _) (mono_total d b _)

theorem exposed_maximal (i : I) : (system d).Exposed i ↔ maximal d i := by
  constructor
  · intro ex j le
    obtain ⟨w,_,h,same⟩ := (system d).exposed_rep ex
    have tie : w.val j = w.val i := le_antisymm (h j) (mono_total d le w.word)
    exact ((equivalent_iff d i j).mp (((system d).equiv_iff i j).mpr
      (fun z => (same _ tie z).symm))).2
  · intro maximality
    let rivals := univ.filter fun j => ¬(system d).Equivalent i j
    have witness (j : rivals) : ∃ t, (d i).token t ∧ ¬(d j.val).token t := by
      apply Classical.byContradiction
      intro no
      have sub : (d i).Included (d j.val) :=
        fun t h => Classical.byContradiction (fun bad => no ⟨t,h,bad⟩)
      exact (mem_filter.mp j.property).2 ((equivalent_iff d i _).mpr
        ⟨sub,maximality _ sub⟩)
    choose t ht using witness
    let xs := (univ : Finset rivals).toList.map t
    apply (system d).exposed_of_strict (w:=batchLoop d xs)
    intro j ne
    rw [batch_value,batch_value]
    have total (k : I) : score (d k).savings xs = ∑ u : rivals, (d k).savings (t u) := by
      simp [score,xs,List.map_map,Function.comp_def]
    rw [total,total]
    have mem : j ∈ rivals := mem_filter.mpr ⟨mem_univ _,ne⟩
    refine sum_lt_sum ?_ ⟨⟨j,mem⟩,mem_univ _,Dictionary.separates (ht ⟨j,mem⟩).1 (ht ⟨j,mem⟩).2⟩
    intro u _
    rw [Dictionary.savings,Dictionary.savings,Dictionary.best_token (ht u).1]
    exact_mod_cast (d j).best_bound _

theorem representatives : (system d).Reps (maxima d) := by
  refine ⟨fun i h => (exposed_maximal d i).mpr ((mem_maxima d i).mp h),?_⟩
  intro i h
  exact ⟨i,(mem_maxima d i).mpr ((exposed_maximal d i).mp h),fun _ _ => rfl⟩

theorem maxima_nonempty [Nonempty I] : (maxima d).Nonempty := by
  obtain ⟨i,h,_⟩ := (system d).reps_win (representatives d) (batchLoop d [])
  exact ⟨i,h⟩

end Menu
end
end SSM.Rows
#print axioms SSM.Rows.Menu.exposed_maximal
#print axioms SSM.Rows.Menu.representatives
