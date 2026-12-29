import ExposedLoops
import Separation

/-! A rational tie along a segment without a perturbation oracle.
Intersect two current leaders by a positive integral combination. If a
third leader beats both at this tie, restrict to the appropriate half
and eliminate one more action. -/
namespace SSM.Exposed.System.Loop
noncomputable section
open scoped Classical
open Separation Finset
variable {Q A J : Type} {d : System Q A J}

def blend (x y : d.Loop) (p q : J) :=
  (x.times (y.val q-y.val p).toNat).join (y.times (x.val p-x.val q).toNat)

theorem blend_eq {x y : d.Loop} {p q : J} (a : x.val q < x.val p)
    (b : y.val p < y.val q) (i : J) :
    (x.blend y p q).val i =
    (y.val q-y.val p)*x.val i + (x.val p-x.val q)*y.val i := by
  simp only [blend,join_val,times_val,Int.toNat_of_nonneg (sub_nonneg.mpr a.le),
    Int.toNat_of_nonneg (sub_nonneg.mpr b.le)]

theorem blend_tie {x y : d.Loop} {p q : J} (a : x.val q < x.val p)
    (b : y.val p < y.val q) :
    (x.blend y p q).val p = (x.blend y p q).val q := by
  rw [blend_eq a b,blend_eq a b]
  ring

theorem blend_flat {x y : d.Loop} {p q : J} (a : x.val q < x.val p)
    (b : y.val p < y.val q) {i j : J} (l : x.val i ≤ x.val j) (r : y.val i ≤ y.val j) :
    (x.blend y p q).val i ≤ (x.blend y p q).val j := by
  rw [blend_eq a b,blend_eq a b]
  exact add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr b.le))
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr a.le))

theorem blend_strict {x y : d.Loop} {p q : J} (a : x.val q < x.val p)
    (b : y.val p < y.val q) {i j : J} (l : x.val i < x.val j) (r : y.val i < y.val j) :
    (x.blend y p q).val i < (x.blend y p q).val j := by
  rw [blend_eq a b,blend_eq a b]
  exact add_lt_add (mul_lt_mul_of_pos_left l (sub_pos.mpr b))
    (mul_lt_mul_of_pos_left r (sub_pos.mpr a))

variable [Fintype J]

theorem tie_aux (slope : J → ℤ) (pool : Finset J) (x y : d.Loop)
    (hx : x.Rich) (hy : y.Rich) (p q : J) (wx : Wins x.val p) (wy : Wins y.val q)
    (diff : slope p ≠ slope q)
    (out : ∀ i ∉ pool, ∃ j, x.val i < x.val j ∧ y.val i < y.val j) :
    ∃ (z : d.Loop) (a b : J), z.Rich ∧ Wins z.val a ∧ Wins z.val b ∧ slope a ≠ slope b := by
  induction pool using Finset.strongInductionOn generalizing x y p q with
  | _ pool ih =>
    by_cases a : x.val q < x.val p
    swap
    · exact ⟨x,p,q,hx,wx,fun j => (wx j).trans (le_of_not_gt a),diff⟩
    by_cases b : y.val p < y.val q
    swap
    · exact ⟨y,p,q,hy,fun j => (wy j).trans (le_of_not_gt b),wy,diff⟩
    let z := x.blend y p q
    have rich : z.Rich := (hx.times (show 0 < (y.val q - y.val p).toNat by omega)).join _
    have e : z.val p = z.val q := blend_tie a b
    obtain ⟨i,_,wi⟩ := exists_max_image univ z.val ⟨p,mem_univ _⟩
    have w : Wins z.val i := fun j => wi j (mem_univ _)
    by_cases top : z.val i ≤ z.val p
    · exact ⟨z,p,q,rich,fun j => (w j).trans top,fun j => ((w j).trans top).trans_eq e,diff⟩
    have lp : z.val p < z.val i := lt_of_not_ge top
    have lq : z.val q < z.val i := e ▸ lp
    by_cases same : slope p = slope i
    · have mem : p ∈ pool := by
        apply Classical.byContradiction
        intro h
        obtain ⟨j,l,_⟩ := out p h
        exact not_lt_of_ge (wx j) l
      refine ih _ (erase_ssubset mem) z y rich hy i q w wy (by rwa [← same]) ?_
      intro j hj
      by_cases eq : j = p
      · subst j
        exact ⟨i,lp,lt_of_not_ge (fun le => not_le_of_gt lp (blend_flat a b (wx i) le))⟩
      · obtain ⟨t,l,r⟩ := out j (fun h => hj (mem_erase.mpr ⟨eq,h⟩))
        exact ⟨t,blend_strict a b l r,r⟩
    · have mem : q ∈ pool := by
        apply Classical.byContradiction
        intro h
        obtain ⟨j,_,l⟩ := out q h
        exact not_lt_of_ge (wy j) l
      refine ih _ (erase_ssubset mem) x z hx rich p i wx w same ?_
      intro j hj
      by_cases eq : j = q
      · subst j
        exact ⟨i,lt_of_not_ge (fun le => not_le_of_gt lq (blend_flat a b le (wy i))),lq⟩
      · obtain ⟨t,l,r⟩ := out j (fun h => hj (mem_erase.mpr ⟨eq,h⟩))
        exact ⟨t,l,blend_strict a b l r⟩

theorem tie (slope : J → ℤ) (x y : d.Loop) (hx : x.Rich) (hy : y.Rich)
    (p q : J) (wx : Wins x.val p) (wy : Wins y.val q) (diff : slope p ≠ slope q) :
    ∃ (z : d.Loop) (a b : J), z.Rich ∧ Wins z.val a ∧ Wins z.val b ∧ slope a ≠ slope b :=
  tie_aux slope univ x y hx hy p q wx wy diff (by simp)

end
end SSM.Exposed.System.Loop
#print axioms SSM.Exposed.System.Loop.tie
