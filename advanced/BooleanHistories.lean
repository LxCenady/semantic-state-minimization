import BooleanSeparation

/-! On ordinary histories the Boolean language preserves exactly the
profile of nonzero rows. Zero-only rows can carry additional finite data. -/
namespace SSM.BooleanTable
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests
variable {m n : ℕ} (P : Table m n)

def pad (x : Counts n) : Counts (size P) :=
  Fin.addCases (motive:=fun _ => ℕ) x (fun _ => 0)

theorem pad_old (x : Counts n) (j : Fin n) : pad P x (old P j) = x j :=
  Fin.addCases_left _

theorem pad_mark (x : Counts n) (t : Tag P) : pad P x (mark P t) = 0 :=
  Fin.addCases_right _

theorem pad_on (x : Counts n) (t : Tag P) :
    On (maskSet P t) (pad P x) ↔ On (domain P (index P t)) x := by
  constructor
  · intro h j hj
    exact (pad_old P x j).symm.trans (h _ (mt (old_mask P j t).mp hj))
  · intro h a ha
    rcases split_letters P a with ⟨j,rfl⟩|⟨u,rfl⟩
    · exact (pad_old P x j).trans (h _ (mt (old_mask P j t).mpr ha))
    · exact pad_mark P x u

theorem pad_value (x : Counts n) (t : Tag P) :
    value P t (vec (pad P x)) = score P (index P t) (vec x) := by
  have e : vec (pad P x) = embed P (vec x) := by
    funext a
    rcases split_letters P a with ⟨j,rfl⟩|⟨u,rfl⟩
    · simp only [embed_old,vec,pad_old]
    · simp only [embed_mark,vec,pad_mark,Nat.cast_zero]
  rw [value,LinearMap.comp_apply,e,collapse_embed]

theorem positive_letter (t : Tag P) :
    ∃ a ∈ maskSet P t, 0 < value P t (Pi.single a 1) := by
  rcases lt_or_gt_of_ne (pivot_ne P t) with neg|pos
  · exact ⟨mark P t,(mark_mask P t t).mpr rfl,by rw [value_mark]; exact neg_pos.mpr neg⟩
  · exact ⟨old P (pivot P t),(old_mask P _ t).mpr (pivot_valid P t),by rwa [value_old]⟩

/-- A successful probe forces the other history to lie in the same mask. -/
theorem future_on (t : Tag P) {x y : Counts (size P)}
    (rel : Future (bit P) x y) (hx : On (maskSet P t) x) : On (maskSet P t) y := by
  obtain ⟨a,ha,pos⟩ := positive_letter P t
  let u : Counts (size P) := Pi.single a 1
  have onU : On (maskSet P t) (x+u) :=
    (on_add _ _ _).mpr ⟨hx,unit_on ha _⟩
  have win := (compare_score P t onU hx).mpr (by
    rw [vec_add,map_add,lt_add_iff_pos_right]
    exact (vec_unit a).symm ▸ pos)
  rw [add_assoc,rel] at win
  obtain ⟨s,onS,_,_⟩ := (bit_iff P _).mp win
  have e : t = s := by
    apply (mark_mask P t s).mp
    by_contra h
    have loser := onS _ h
    rw [← add_assoc] at loser
    exact marker_present P t (y+u) x loser
  exact ((on_add _ _ _).mp (e.symm ▸ onS)).1

open scoped Classical

theorem live_answer (t : Tag P) (x : Counts n) :
    readTable P x (index P t) = if On (maskSet P t) (pad P x)
      then some (value P t (vec (pad P x))) else none := by
  simp only [table_value,pad_on,pad_value]

theorem ordinary_future (x y : Counts n) :
    Future (bit P) (pad P x) (pad P y) ↔
      ∀ t, readTable P x (index P t) = readTable P y (index P t) := by
  constructor
  · intro rel t
    rw [live_answer,live_answer]
    have back : Future (bit P) (pad P y) (pad P x) := fun z => (rel z).symm
    by_cases hx : On (maskSet P t) (pad P x)
    · have hy := future_on P t rel hx
      rw [if_pos hx,if_pos hy,detect P t _ _ hx hy rel]
    · rw [if_neg hx,if_neg (mt (future_on P t back) hx)]
  · intro eq z
    rw [Bool.eq_iff_iff,bit_iff,bit_iff]
    apply exists_congr
    intro t
    have rowEq := eq t
    rw [live_answer,live_answer] at rowEq
    simp only [on_add,Pi.add_apply,pad_mark,zero_add,vec_add,map_add]
    by_cases hx : On (maskSet P t) (pad P x) <;>
      by_cases hy : On (maskSet P t) (pad P y) <;> simp [hx,hy] at rowEq ⊢
    simp only [rowEq,iff_self,implies_true]

theorem exact_future (allLive : ∀ i, ∃ j, row P i j ≠ 0) (x y : Counts n) :
    Future (bit P) (pad P x) (pad P y) ↔ Future (readTable P) x y := by
  rw [ordinary_future]
  constructor
  · intro eq
    apply table_future
    funext i
    obtain ⟨j,h⟩ := allLive i
    obtain ⟨t,rfl⟩ := covers P h
    exact eq t
  · intro eq t
    have h : readTable P x = readTable P y := by simpa using eq 0
    exact congrFun h _

/-- A specified zero in column 0, a blank in column 1. -/
def zeroExample : Table 1 2 := fun _ j => if j = 0 then some 0 else none

theorem lost_status :
    ∃ x y, Future (bit zeroExample) (pad zeroExample x) (pad zeroExample y) ∧
      ¬ Future (readTable zeroExample) x y := by
  let y : Counts 2 := Pi.single 1 1
  refine ⟨0,y,(ordinary_future _ _ _).mpr ?_,?_⟩
  · intro t
    exfalso
    apply pivot_ne zeroExample t
    simp only [row,zeroExample]
    split <;> rfl
  · intro h
    have e : readTable zeroExample 0 0 = readTable zeroExample y 0 := by
      simpa using congrFun (h 0) 0
    have ok : On (domain zeroExample 0) (0 : Counts 2) := fun _ _ => rfl
    have bad : ¬ On (domain zeroExample 0) y := by
      intro onY
      have h1 := onY 1 (by simp [in_domain,zeroExample])
      simp [y] at h1
    simp only [table_value,if_pos ok,if_neg bad] at e
    cases e

end SSM.BooleanTable
#print axioms SSM.BooleanTable.ordinary_future
#print axioms SSM.BooleanTable.exact_future
#print axioms SSM.BooleanTable.lost_status
