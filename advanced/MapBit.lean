import MapSupportFuture
import MapRange
import MapUnary

/-! Realize the entire hidden family by one bit on the *same* alphabet.
This preserves all fixed maps and the adaptive exponent. For a partial
table the exact equivalence includes the support tag. No general claim
that the original query can be decoded from this bit is made. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

variable (H : Family n)

theorem bit_hidden (reg : Regular H) : hidden (bit H) = H := by
  have f : ∀ x y, Future (bit H) x y ↔ Future (realize H) x y := by
    intro x y
    rw [bit_future_iff H reg]
    constructor
    · rintro ⟨same,e⟩
      apply realize_future H reg rfl same.symm
      simpa only [neg_sub] using (H _).neg_mem e
    · intro a
      have eq : realize H x = realize H y := by simpa using a 0
      obtain ⟨same,e⟩ := Prod.mk.inj eq
      refine ⟨same,?_⟩
      rw [← tests_zero,map_sub,same]
      rw [same] at e
      rw [e,sub_self]
  have eq : hidden (bit H) = hidden (realize H) := by
    funext S
    simp only [SSM.Semantic.hidden,moves,f]
  exact eq.trans (realize_hidden H reg)

theorem bit_representation :
    (∃ b : Counts n → Bool, hidden b = H) ↔ Regular H := by
  constructor
  · rintro ⟨b,rfl⟩
    exact hidden_regular b
  · exact fun r => ⟨bit H,bit_hidden H r⟩

variable (f : Counts n → Y)
def binary := bit (hidden f)

theorem binary_result :
    hidden (binary f) = hidden f ∧ Same f (binary f) ∧ degree (binary f) = degree f := by
  have h : hidden (binary f) = hidden f := bit_hidden _ (hidden_regular f)
  refine ⟨h,(same_good _ _).mpr ?_,le_antisymm (degree_anti _ _ h.ge) (degree_anti _ _ h.le)⟩
  simp only [Good,h,forall_const,iff_self]

theorem binary_interval :
    {k | ∃ b : Counts n → Bool, Same f b ∧ degree b = k} = Set.Icc (low f) (high f) := by
  rw [← interval]
  ext k
  constructor
  · rintro ⟨b,h,d⟩
    exact ⟨_,b,h,d⟩
  · rintro ⟨_,g,h,rfl⟩
    obtain ⟨_,e,s⟩ := binary_result g
    exact ⟨binary g,fun w A => (h w A).trans (e w A),s⟩

theorem binary_full_interval [NeZero n] :
    {k | ∃ b : Counts n → Bool, (∀ w : ℕ, ∀ A : Counter n w,
      Online b A ↔ Function.Injective A) ∧ degree b = k} = Set.Icc 1 n := by
  rw [← full_interval,interval,← binary_interval]
  ext k
  simp only [Set.mem_setOf_eq,Same,SSM.FaceExponential.injective_iff]
  constructor <;> rintro ⟨b,h,e⟩ <;> exact ⟨b,fun w A => (h w A).symm,e⟩

theorem table_support_bit {m : ℕ} (P : Table m n) (x y : Counts n) :
    Future (binary (readTable P)) x y ↔
    supp x = supp y ∧ readTable P x = readTable P y := by
  rw [binary,bit_future_iff _ (hidden_regular _)]
  refine and_congr_right fun same => ?_
  have hx : On (supp x) x := on_iff.mpr (Finset.Subset.refl _)
  have hy : On (supp x) y := on_iff.mpr same.ge
  constructor
  · intro h
    have onv : On (supp x) (vec y - vec x) := hidden_on _ h
    have e := (table_spec P _ _ onv).mp h
    funext i
    have ok : On (domain P i) x ↔ On (domain P i) y := by rw [on_iff,on_iff,same]
    rw [table_value,table_value]
    by_cases a : On (domain P i) x
    · have b := e i (on_iff.mp a)
      rw [map_sub,sub_eq_zero] at b
      rw [if_pos a,if_pos (ok.mp a),b]
    · rw [if_neg a,if_neg (mt ok.mpr a)]
  · intro e
    exact Submodule.subset_span ⟨y,x,hy,hx,table_future P e.symm,rfl⟩

end
end SSM.MapCore

#print axioms SSM.MapCore.bit_representation
#print axioms SSM.MapCore.binary_result
#print axioms SSM.MapCore.binary_full_interval
#print axioms SSM.MapCore.table_support_bit
