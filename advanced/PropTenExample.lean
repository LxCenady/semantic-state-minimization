import PropTenLimit

/-! The separation at α = 2/3 and ε = 1/6. -/
namespace SSM.Slice
noncomputable section

def thirds : Rate := ⟨2/3,by norm_num,by norm_num⟩

theorem thirds_bound {δ : ℝ} (p : 0 < δ) :
    1 ≤ (thirds.online δ:ℝ)*δ^2 := by
  have ge := thirds.online_bound (k:=1) (u:=1/2) p (by decide) (by norm_num)
    (by norm_num) (by norm_num [thirds])
  have eq : thirds.base + thirds.excess 1 (1/2) = 1 := by
    norm_num [thirds,Rate.base,Rate.excess,Rate.factor,min_def]
  rwa [eq] at ge

theorem eight : thirds.snap (1/3) = 8 := by
  have a : bins (1/3) 1 = 3 := by norm_num [bins]
  have b : bins (1/3) thirds.a = 2 := by norm_num [thirds,bins]
  rw [Rate.snap,a,b]
  decide

theorem nine_aux (n : ℕ) (h : 1 ≤ (n:ℝ)*(1/3)^2) : 9 ≤ n := by
  have e : (9:ℝ) ≤ n := by linarith
  exact_mod_cast e

theorem eight_nine : thirds.snap (1/3) = 8 ∧ 9 ≤ thirds.online (1/3) :=
  ⟨eight,nine_aux _ (thirds_bound (δ:=1/3) (by norm_num))⟩

end
end SSM.Slice
#print axioms SSM.Slice.eight_nine
