import Mathlib.Tactic

/-! Elementary finite interval integration by splitting only at endpoints. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open Finset

structure Segment where
  lo : ℝ
  hi : ℝ
  good : lo ≤ hi

namespace Segment
variable (s : Segment)

def has (x : ℝ) := s.lo ≤ x ∧ x ≤ s.hi
def cut (x : ℝ) := min s.hi (max s.lo x)
def width := s.hi-s.lo

theorem monotone : Monotone s.cut :=
  fun _ _ le => min_le_min le_rfl (max_le_max le_rfl le)

theorem inside {x : ℝ} (h : s.has x) : s.cut x = x := by
  rw [cut,max_eq_right h.1,min_eq_right h.2]

theorem cost (a b : ℝ) : s.cut b - s.cut a ≤ s.width :=
  sub_le_sub (min_le_left _ _) (le_min s.good (le_max_left _ _))

def around (x w : ℝ) (hw : 0 ≤ w) : Segment := ⟨x-w/2,x+w/2,by linarith⟩

theorem width_around {x w : ℝ} {hw : 0 ≤ w} : (around x w hw).width = w := by
  simp only [width,around]
  ring

theorem has_around {x y w : ℝ} {hw : 0 ≤ w} : (around x w hw).has y ↔ |x-y| ≤ w/2 := by
  simp only [has,around,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

end Segment

variable {I : Type} (F : Finset I) (s : I → Segment)
def hits (x : ℝ) := F.filter fun i => (s i).has x
def mass (x : ℝ) := ∑ i ∈ F, (s i).cut x

theorem mass_le (a b : ℝ) :
    mass F s b - mass F s a ≤ ∑ i ∈ F, (s i).width := by
  rw [mass,mass,← sum_sub_distrib]
  exact sum_le_sum fun i _ => (s i).cost a b

theorem integrate_aux (E : Finset ℝ) (a b : ℝ) (n : ℕ)
    (lt : a < b) (cover : ∀ x ∈ Set.Ioo a b, n ≤ (hits F s x).card)
    (ends : ∀ i ∈ F, ((s i).lo ∈ Set.Ioo a b → (s i).lo ∈ E) ∧
      ((s i).hi ∈ Set.Ioo a b → (s i).hi ∈ E)) :
    (n:ℝ)*(b-a) ≤ mass F s b - mass F s a := by
  induction E using Finset.strongInductionOn generalizing a b with
  | _ E ih =>
    by_cases split : ∃ c ∈ E, c ∈ Set.Ioo a b
    · obtain ⟨c,hc,l,u⟩ := split
      have left := ih _ (erase_ssubset hc) a c l
        (fun x hx => cover x ⟨hx.1,hx.2.trans u⟩) (by
          intro i hi
          exact ⟨fun h => mem_erase.mpr ⟨h.2.ne,(ends i hi).1 ⟨h.1,h.2.trans u⟩⟩,
            fun h => mem_erase.mpr ⟨h.2.ne,(ends i hi).2 ⟨h.1,h.2.trans u⟩⟩⟩)
      have right := ih _ (erase_ssubset hc) c b u
        (fun x hx => cover x ⟨l.trans hx.1,hx.2⟩) (by
          intro i hi
          exact ⟨fun h => mem_erase.mpr ⟨h.1.ne',(ends i hi).1 ⟨l.trans h.1,h.2⟩⟩,
            fun h => mem_erase.mpr ⟨h.1.ne',(ends i hi).2 ⟨l.trans h.1,h.2⟩⟩⟩)
      linarith
    · obtain ⟨x,ax,xb⟩ := exists_between lt
      have ge : (n:ℝ) ≤ (hits F s x).card := by exact_mod_cast cover x ⟨ax,xb⟩
      refine (mul_le_mul_of_nonneg_right ge (sub_nonneg.mpr lt.le)).trans ?_
      rw [mass,mass,← sum_sub_distrib]
      calc
        _ = ∑ _i ∈ hits F s x, (b-a) := by simp [mul_sub]
        _ = ∑ i ∈ hits F s x, ((s i).cut b - (s i).cut a) := by
          refine sum_congr rfl ?_
          intro i hi
          obtain ⟨fi,lo,up⟩ := mem_filter.mp hi
          have low : (s i).lo ≤ a := by
            apply le_of_not_gt
            intro h
            have hit : (s i).lo ∈ Set.Ioo a b := ⟨h,lo.trans_lt xb⟩
            exact split ⟨_,(ends i fi).1 hit,hit⟩
          have high : b ≤ (s i).hi := by
            apply le_of_not_gt
            intro h
            have hit : (s i).hi ∈ Set.Ioo a b := ⟨ax.trans_le up,h⟩
            exact split ⟨_,(ends i fi).2 hit,hit⟩
          rw [(s i).inside (x:=a) ⟨low,lt.le.trans high⟩,
              (s i).inside (x:=b) ⟨low.trans lt.le,high⟩]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => sub_nonneg.mpr ((s i).monotone lt.le)

theorem integrate (a b : ℝ) (n : ℕ) (lt : a < b)
    (cover : ∀ x ∈ Set.Ioo a b, n ≤ (hits F s x).card) :
    (n:ℝ)*(b-a) ≤ mass F s b - mass F s a := by
  refine integrate_aux F s ((F.image fun i => (s i).lo) ∪ (F.image fun i => (s i).hi))
    a b n lt cover ?_
  intro i hi
  exact ⟨fun _ => mem_union_left _ (mem_image_of_mem _ hi),
    fun _ => mem_union_right _ (mem_image_of_mem _ hi)⟩

theorem cover_length {b : ℝ} (pos : 0 < b)
    (cover : ∀ x ∈ Set.Ioo 0 b, ∃ i ∈ F, (s i).has x) :
    b ≤ ∑ i ∈ F, (s i).width := by
  have h : ∀ x ∈ Set.Ioo 0 b, 1 ≤ (hits F s x).card := by
    intro x hx
    obtain ⟨i,hi,h⟩ := cover x hx
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  simpa using (integrate F s 0 b 1 pos h).trans (mass_le F s 0 b)

end
end SSM.Slice
#print axioms SSM.Slice.integrate
#print axioms SSM.Slice.cover_length
