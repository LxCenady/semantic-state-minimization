import Priority
import FixedTransfer

/-! The Boolean example directly on words. The unrestricted lower bound
even allows the length to be public, a separate code at each cut, and
an arbitrary answer function of the code and the entire suffix. -/
namespace SSM.Priority
noncomputable section
open scoped Classical
open SSM.Semantic SSM.Growth
variable {m k : ℕ}

def batch (i : Fin m) (a b : ℕ) : Word (m+m) :=
  List.replicate a (up i) ++ List.replicate b (down i)

theorem counts_at (i : Fin m) (a b : ℕ) :
    hist (batch i a b) (up i) = a ∧ hist (batch i a b) (down i) = b ∧
    noHigher (hist (batch i a b)) i := by
  have p := disjoint i i
  refine ⟨?_,?_,?_⟩
  · simp [hist,batch,List.count_replicate,beq_iff_eq,p,p.symm]
  · simp [hist,batch,List.count_replicate,beq_iff_eq,p,p.symm]
  · intro j hj
    have u : up i ≠ j := by rintro rfl; simp [level_up] at hj
    have d : down i ≠ j := by rintro rfl; simp [level_down] at hj
    simp [hist,batch,List.count_replicate,beq_iff_eq,u,d]

theorem compare (i : Fin m) (t : ℕ) (a b : Fin (t+1)) :
    alarm m (hist (batch i a (t-a) ++ batch i (t-b) b)) = true ↔ b < a := by
  by_cases ht : t = 0
  · subst t
    have aa : a = 0 := by omega
    have bb : b = 0 := by omega
    simp [aa,bb,batch,alarm,hist]
  obtain ⟨p,q,h⟩ := counts_at i a (t-a)
  obtain ⟨r,s,g⟩ := counts_at i (t-b) b
  rw [hist_append,alarm_top _ i ((noHigher_add _ _ _).mpr ⟨h,g⟩)]
  · simp only [Pi.add_apply,p,q,r,s]
    omega
  · by_cases ha : a.val = 0
    · exact ⟨down i,level_down _,by simp only [Pi.add_apply,q,s]; omega⟩
    · exact ⟨up i,level_up _,by simp only [Pi.add_apply,p,r]; omega⟩

theorem cut_lower (i : Fin m) (t : ℕ) {C : Type} [DecidableEq C]
    (code : Word (m+m) → C) (answer : C → Word (m+m) → Bool)
    (ok : ∀ u v : Word (m+m), u.length = t → v.length = t →
      answer (code u) v = alarm m (hist (u++v))) :
    t+1 ≤ (((words (m+m) t).filter fun w => w.length = t).image code).card := by
  let u (a : Fin (t+1)) := batch i a (t-a)
  let v (a : Fin (t+1)) := batch i (t-a) a
  have lu (a) : (u a).length = t := by simp [u,batch]; omega
  have lv (a) : (v a).length = t := by simp [v,batch]; omega
  have test (a b) : answer (code (u a)) (v b) = true ↔ b < a := by
    rw [ok _ _ (lu a) (lv b)]
    exact compare i t a b
  have inj : Function.Injective (fun a => code (u a)) := by
    intro a b eq
    change code (u a) = code (u b) at eq
    have e (j) := test a j
    simp only [eq,test] at e
    exact le_antisymm (not_lt.mp fun h => (lt_irrefl b) ((e b).mpr h))
      (not_lt.mp fun h => (lt_irrefl a) ((e a).mp h))
  have sub : Finset.univ.image (fun a => code (u a)) ⊆
      ((words (m+m) t).filter fun w => w.length = t).image code := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
      ⟨(mem_words _ _).mpr (lu a).le,lu a⟩,rfl⟩
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    using Finset.card_le_card sub

theorem horizon_lower (hm : 0 < m) (H : ℕ) {C : Type} [DecidableEq C]
    (init : C) (update : C → Fin (m+m) → C) (read : C → Bool)
    (ok : Correct (alarm m) init update read H) :
    H/2+1 ≤ reached (fun w => w.foldl update init) H := by
  let state := fun w : Word (m+m) => w.foldl update init
  have low := cut_lower ⟨0,hm⟩ (H/2) state (fun c v => read (v.foldl update c))
    (by intro u v hu hv
        simpa only [state,List.foldl_append] using
          ok (u++v) (by rw [List.length_append]; omega))
  apply low.trans
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro w hw
  exact (mem_words _ _).mpr (((Finset.mem_filter.mp hw).2).le.trans (Nat.div_le_self _ _))

theorem fixed_state_lower (A : Counter (m+m) k) {C : Type} [Fintype C] [DecidableEq C]
    (c : C) (u : Space k → C → Fin (m+m) → C) (read : Space k × C → Bool)
    (ok : ∀ w, read (run A c u w) = alarm m (hist w)) (N : ℕ) :
    (N+1)^m ≤ (m+m+1)^(m+m) * reached (run A c u) N :=
  fixed_lower _ (width_exact m) A c u read ok N

end
end SSM.Priority
#print axioms SSM.Priority.separation
#print axioms SSM.Priority.cut_lower
#print axioms SSM.Priority.horizon_lower
#print axioms SSM.Priority.fixed_state_lower
