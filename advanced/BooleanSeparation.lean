import BooleanEncoding

/-! A single suffix, computed from a reference history alone, compares its
score to every other history on the same mask. All counts are natural. -/
namespace SSM.BooleanTable
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests

variable {m n : ℕ} (P : Table m n)

theorem balance (a b : ℚ) (hb : b ≠ 0) :
    let r := a / b
    (r.den : ℚ)*a + ((((-r.num).toNat+1:ℕ):ℚ) - ((r.num.toNat+1:ℕ):ℚ))*b = 0 := by
  intro r
  have e : (r.num.toNat:ℚ) - ((-r.num).toNat:ℚ) = r.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg r.num
  have p : (r.den:ℚ)*a = (r.num:ℚ)*b := by
    rw [← Rat.den_mul_eq_num r,mul_assoc,show r*b = a from div_mul_cancel₀ a hb]
  push_cast
  rw [p,← e]
  ring

theorem one_marker (t : Tag P) {x : Counts (size P)}
    (hx : On (maskSet P t) x) (here : x (mark P t) ≠ 0) :
    bit P x = true ↔ 0 < value P t (vec x) := by
  rw [bit_iff]
  constructor
  · rintro ⟨u,hu,_,pos⟩
    have e : t = u := (mark_mask P t u).mp
      (by by_contra off; exact here (hu _ off))
    exact e.symm ▸ pos
  · exact fun pos => ⟨t,hx,here,pos⟩

theorem on_times {x : Counts n} {S : Face n} (h : On S x) (r : ℕ) :
    On S (r • x) := by
  intro a ha
  rw [Pi.smul_apply,h a ha,smul_zero]

theorem vec_unit (j : Fin n) :
    vec (Pi.single j 1) = (Pi.single j 1 : Space n) := by
  funext i
  by_cases h : i = j <;> simp [vec,Pi.single_apply,h]

def pads (t : Tag P) (r : ℚ) : Counts (size P) :=
  ((-r.num).toNat+1) • (Pi.single (old P (pivot P t)) 1 : Counts _) +
  (r.num.toNat+1) • (Pi.single (mark P t) 1 : Counts _)

def ratio (t : Tag P) (y : Counts (size P)) :=
  value P t (vec y) / row P (index P t) (pivot P t)

def suffix (t : Tag P) (y : Counts (size P)) : Counts (size P) :=
  let r := ratio P t y
  (r.den-1) • y + pads P t r

theorem suffix_on (t : Tag P) {y : Counts (size P)} (hy : On (maskSet P t) y) :
    On (maskSet P t) (suffix P t y) := by
  unfold suffix pads
  exact (on_add _ _ _).mpr ⟨on_times hy _,(on_add _ _ _).mpr
    ⟨on_times (unit_on ((old_mask P _ t).mpr (pivot_valid P t)) _) _,
     on_times (unit_on ((mark_mask P t t).mpr rfl) _) _⟩⟩

theorem marker_present (t : Tag P) (x y : Counts (size P)) :
    (x + suffix P t y) (mark P t) ≠ 0 := by
  simp [suffix,pads,Pi.smul_apply,Pi.single_eq_of_ne (apart P (pivot P t) t).symm]

theorem tie (t : Tag P) (y : Counts (size P)) :
    value P t (vec (y + suffix P t y)) = 0 := by
  let r := ratio P t y
  have h : y + suffix P t y = r.den • y + pads P t r := by
    change y + ((r.den-1) • y + pads P t r) = _
    have eq : y + (r.den-1) • y = r.den • y := by
      rw [add_comm,← succ_nsmul,Nat.sub_add_cancel r.den_pos]
    rw [← add_assoc,eq]
  rw [h]
  simp only [pads,vec_add,vec_scale,vec_unit,map_add,map_smul,smul_eq_mul,value_old,value_mark]
  rw [mul_neg,← sub_eq_add_neg,← sub_mul]
  exact balance _ _ (pivot_ne P t)

/-- The same suffix compares *every* input on this mask to the reference. -/
theorem compare_score (t : Tag P) {x y : Counts (size P)}
    (hx : On (maskSet P t) x) (hy : On (maskSet P t) y) :
    bit P (x + suffix P t y) = true ↔ value P t (vec y) < value P t (vec x) := by
  rw [one_marker P t ((on_add _ _ _).mpr ⟨hx,suffix_on P t hy⟩)
    (marker_present P t x y),← tie P t y,vec_add,vec_add,map_add,map_add,add_lt_add_iff_right]

theorem detect (t : Tag P) (x y : Counts (size P))
    (hx : On (maskSet P t) x) (hy : On (maskSet P t) y) (rel : Future (bit P) x y) :
    value P t (vec x) = value P t (vec y) := by
  apply le_antisymm
  · apply le_of_not_gt
    simp only [gt_iff_lt]
    rw [← compare_score P t hx hy,rel,compare_score P t hy hy]
    exact lt_irrefl _
  · apply le_of_not_gt
    simp only [gt_iff_lt]
    rw [← compare_score P t hy hx,← rel,compare_score P t hx hx]
    exact lt_irrefl _

theorem bit_spec : Describes (bit P) (maskSet P) (value P) := by
  apply by_tests _ _ _ (detect P)
  intro x y same eq
  rw [Bool.eq_iff_iff,bit_iff,bit_iff]
  apply exists_congr
  intro t
  have ok : On (maskSet P t) x ↔ On (maskSet P t) y := by rw [on_iff,on_iff,same]
  have alive : x (mark P t) ≠ 0 ↔ y (mark P t) ≠ 0 := by
    have e : mark P t ∈ supp x ↔ mark P t ∈ supp y := by rw [same]
    simpa [supp] using e
  by_cases h : On (maskSet P t) x
  · rw [eq t h,alive,ok]
  · simp only [h,mt ok.mpr h,false_and]

end SSM.BooleanTable
#print axioms SSM.BooleanTable.compare_score
#print axioms SSM.BooleanTable.bit_spec
