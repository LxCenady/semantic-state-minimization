import MapCappedRigid

/-! The exact row budgets at every threshold. The first preserves the
whole family of admissible rational counter maps. The second preserves
all hidden spaces, including faces with no good direction of full support. -/
namespace SSM.MapCapped
noncomputable section
open scoped Classical
open Finset SSM.Semantic SSM.FixedMatrix SSM.FaceTests SSM.FaceAntichain SSM.MapCore
variable {n k m : ℕ}

def rowCount (n k : ℕ) : ℕ := if k = 0 then 0 else if k < n then n.choose k else n

theorem clamp (n k : ℕ) :
    capped (n:=n) k = capped (min k n) := by
  funext x
  have h : (supp x).card ≤ n := by simpa using Finset.card_le_univ (supp x)
  simp [capped,le_min_iff,h]

theorem all_faces (n k : ℕ) :
    IsLeast {m : ℕ | ∃ P : Table m n, ∀ S,
      hidden (readTable P) S = hidden (capped k) S}
      (n.choose (min k n) * min k n) := by
  rw [clamp n k,← capped_count (min_le_right k n)]
  exact FaceMinimal.exact_minimum _

theorem via_all_faces (n k : ℕ) :
    ∃ P : Table (n.choose (min k n) * min k n) n, Same k P := by
  obtain ⟨P,hP⟩ := (all_faces n k).1
  exact ⟨P,fun _ A => FaceMinimal.online_equiv _ _ hP A⟩

theorem all_thresholds (n k : ℕ) :
    IsLeast {m : ℕ | ∃ P : Table m n, Same k P} (rowCount n k) := by
  by_cases zero : k = 0
  · subst k
    have h := via_all_faces n 0
    rw [min_eq_left (Nat.zero_le n),Nat.mul_zero] at h
    exact ⟨h,fun _ _ => Nat.zero_le _⟩
  by_cases lt : k < n
  · simpa [rowCount,zero,lt] using exact_minimum (Nat.pos_of_ne_zero zero) lt
  · have wide := le_of_not_gt lt
    rw [rowCount,if_neg zero,if_neg lt]
    have h := via_all_faces n k
    rw [min_eq_right wide,Nat.choose_self,one_mul] at h
    refine ⟨h,?_⟩
    rintro m ⟨P,h⟩
    exact wide_lower h wide

theorem separation (pos : 0 < k) (lt : k < n) :
    IsLeast {m : ℕ | ∃ P : Table m n, Same k P} (n.choose k) ∧
    IsLeast {m : ℕ | ∃ P : Table m n, ∀ S,
      hidden (readTable P) S = hidden (capped k) S} (n.choose k * k) ∧
    ∀ (m : ℕ) (P : Table m n), (Same k P ∧ m = n.choose k) ↔ NormalForm k P :=
  ⟨exact_minimum pos lt,by simpa [min_eq_left lt.le] using all_faces n k,
    fun _ _ => optimal_iff pos⟩

theorem strict_gap (two : 1 < k) (lt : k < n) :
    ∃ P : Table (n.choose k) n, Same k P ∧
      ¬ ∃ Q : Table (n.choose k) n, FaceMinimal.Preserves (capped k) Q := by
  obtain ⟨P,h⟩ := upper (by omega : 0 < k) lt
  refine ⟨P,h,?_⟩
  rintro ⟨Q,pres⟩
  have lo := (separation (by omega : 0 < k) lt).2.1.2 ⟨Q,pres⟩
  exact not_lt_of_ge lo (by simpa using Nat.mul_lt_mul_of_pos_left two (Nat.choose_pos lt.le))

end
end SSM.MapCapped
#print axioms SSM.MapCapped.all_thresholds
#print axioms SSM.MapCapped.all_faces
#print axioms SSM.MapCapped.separation
#print axioms SSM.MapCapped.strict_gap
