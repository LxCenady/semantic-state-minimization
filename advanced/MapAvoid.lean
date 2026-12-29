import MapCore

/-! Two colors on nine indices force a monochromatic three-term
progression. Neither affine line can hit three dyadic targets in
arithmetic progression of its indices, even modulo a subspace. -/
namespace SSM.MapCore
open SSM.Semantic

theorem dyadic_eq {i j k : ℕ} (h : (2:ℚ)^i + (2:ℚ)^j = (2:ℚ)^k) : i = j := by
  have impossible (x y : ℕ) (lt : x < y) (e : (2:ℚ)^x + (2:ℚ)^y = (2:ℚ)^k) : False := by
    have mono : StrictMono (fun n : ℕ => (2:ℚ)^n) := pow_right_strictMono₀ (by norm_num)
    have p : 0 < (2:ℚ)^x := by positivity
    have q : y < k := mono.lt_iff_lt.mp (show (2:ℚ)^y < (2:ℚ)^k by linarith)
    have l : (2:ℚ)^(y+1) ≤ (2:ℚ)^k := mono.monotone q
    rw [pow_succ] at l
    have c : (2:ℚ)^x < (2:ℚ)^y := mono lt
    linarith
  rcases lt_trichotomy i j with t|t|t
  · exact (impossible i j t h).elim
  · exact t
  · exact (impossible j i t ((add_comm _ _).trans h)).elim

def progressions : List (ℕ × ℕ) :=
  [(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),
   (0,2),(1,2),(2,2),(3,2),(4,2),(0,3),(1,3),(2,3),(0,4)]

def hasTriple (c : ℕ → Bool) : Bool :=
  progressions.any fun (x,d) => c x == c (x+d) && c (x+d) == c (x+2*d)

set_option maxHeartbeats 2000000 in
theorem triple_table (a b c d e f g h i : Bool) :
    hasTriple (fun x => [a,b,c,d,e,f,g,h,i][x]?.getD false) = true := by
  revert a b c d e f g h i
  decide

theorem nine (c : ℕ → Bool) :
    ∃ x d : ℕ, 0 < d ∧ x + 2*d < 9 ∧ c x = c (x+d) ∧ c (x+d) = c (x+2*d) := by
  have h := triple_table (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)
  have t : hasTriple c = true := by
    unfold hasTriple progressions at h ⊢
    exact h
  obtain ⟨⟨x,d⟩,hm,hc⟩ := List.any_eq_true.mp t
  have lim : ∀ z ∈ progressions, 0 < z.2 ∧ z.1 + 2*z.2 < 9 := by decide
  exact ⟨x,d,(lim _ hm).1,(lim _ hm).2,by simpa using hc⟩

end SSM.MapCore

#print axioms SSM.MapCore.dyadic_eq
#print axioms SSM.MapCore.nine
