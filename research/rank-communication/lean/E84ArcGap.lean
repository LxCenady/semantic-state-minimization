import E84ArcCert
import E84Constant
open Real
noncomputable section
namespace E84.Arc
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-! A strict comparison with the integral in the explicit formula of
Theorem 1.3, as opposed to a comparison with its reported decimal bound. -/

private theorem y1 : branch ((6171875:ℝ)/10000000) ≤ (43100:ℝ)/10000000 := by
  have h := node_cap (x:=6171875) (y:=43100) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t1 :
    area ((6171875:ℝ)/10000000)-area (2⁻¹:ℝ) ≤ (((6171875:ℝ)/10000000)-(2⁻¹:ℝ))*((514:ℝ)/10000)+
      (48366:ℝ)/10000*(branch ((6171875:ℝ)/10000000)-branch (2⁻¹:ℝ)) := by
  have h := segment (x:=(2⁻¹:ℝ)) (y:=((6171875:ℝ)/10000000)) (p:=965) (a:=514) (b:=48366)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem y2 : branch ((7187500:ℝ)/10000000) ≤ (202600:ℝ)/10000000 := by
  have h := node_cap (x:=7187500) (y:=202600) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t2 :
    area ((7187500:ℝ)/10000000)-area ((6171875:ℝ)/10000000) ≤ (((7187500:ℝ)/10000000)-((6171875:ℝ)/10000000))*((2109:ℝ)/10000)+
      (28784:ℝ)/10000*(branch ((7187500:ℝ)/10000000)-branch ((6171875:ℝ)/10000000)) := by
  have h := segment (x:=((6171875:ℝ)/10000000)) (y:=((7187500:ℝ)/10000000)) (p:=864) (a:=2109) (b:=28784)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem y3 : branch ((8046875:ℝ)/10000000) ≤ (502800:ℝ)/10000000 := by
  have h := node_cap (x:=8046875) (y:=502800) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t3 :
    area ((8046875:ℝ)/10000000)-area ((7187500:ℝ)/10000000) ≤ (((8046875:ℝ)/10000000)-((7187500:ℝ)/10000000))*((4325:ℝ)/10000)+
      (19490:ℝ)/10000*(branch ((8046875:ℝ)/10000000)-branch ((7187500:ℝ)/10000000)) := by
  have h := segment (x:=((7187500:ℝ)/10000000)) (y:=((8046875:ℝ)/10000000)) (p:=741) (a:=4325) (b:=19490)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem y4 : branch ((8750000:ℝ)/10000000) ≤ (960800:ℝ)/10000000 := by
  have h := node_cap (x:=8750000) (y:=960800) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t4 :
    area ((8750000:ℝ)/10000000)-area ((8046875:ℝ)/10000000) ≤ (((8750000:ℝ)/10000000)-((8046875:ℝ)/10000000))*((7227:ℝ)/10000)+
      (13438:ℝ)/10000*(branch ((8750000:ℝ)/10000000)-branch ((8046875:ℝ)/10000000)) := by
  have h := segment (x:=((8046875:ℝ)/10000000)) (y:=((8750000:ℝ)/10000000)) (p:=606) (a:=7227) (b:=13438)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem y5 : branch ((9296875:ℝ)/10000000) ≤ (1594200:ℝ)/10000000 := by
  have h := node_cap (x:=9296875) (y:=1594200) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t5 :
    area ((9296875:ℝ)/10000000)-area ((8750000:ℝ)/10000000) ≤ (((9296875:ℝ)/10000000)-((8750000:ℝ)/10000000))*((11110:ℝ)/10000)+
      (8971:ℝ)/10000*(branch ((9296875:ℝ)/10000000)-branch ((8750000:ℝ)/10000000)) := by
  have h := segment (x:=((8750000:ℝ)/10000000)) (y:=((9296875:ℝ)/10000000)) (p:=463) (a:=11110) (b:=8971)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem y6 : branch ((9687500:ℝ)/10000000) ≤ (2426300:ℝ)/10000000 := by
  have h := node_cap (x:=9687500) (y:=2426300) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t6 :
    area ((9687500:ℝ)/10000000)-area ((9296875:ℝ)/10000000) ≤ (((9687500:ℝ)/10000000)-((9296875:ℝ)/10000000))*((16484:ℝ)/10000)+
      (5543:ℝ)/10000*(branch ((9687500:ℝ)/10000000)-branch ((9296875:ℝ)/10000000)) := by
  have h := segment (x:=((9296875:ℝ)/10000000)) (y:=((9687500:ℝ)/10000000)) (p:=319) (a:=16484) (b:=5543)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem y7 : branch ((9921875:ℝ)/10000000) ≤ (3500200:ℝ)/10000000 := by
  have h := node_cap (x:=9921875) (y:=3500200) (m:=10000000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Tail]) (by norm_num [Half]) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t7 :
    area ((9921875:ℝ)/10000000)-area ((9687500:ℝ)/10000000) ≤ (((9921875:ℝ)/10000000)-((9687500:ℝ)/10000000))*((24820:ℝ)/10000)+
      (2846:ℝ)/10000*(branch ((9921875:ℝ)/10000000)-branch ((9687500:ℝ)/10000000)) := by
  have h := segment (x:=((9687500:ℝ)/10000000)) (y:=((9921875:ℝ)/10000000)) (p:=179) (a:=24820) (b:=2846)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

private theorem t8 :
    area 1-area ((9921875:ℝ)/10000000) ≤ (1-((9921875:ℝ)/10000000))*((43220:ℝ)/10000)+
      (741:ℝ)/10000*(branch 1-branch ((9921875:ℝ)/10000000)) := by
  have h := segment (x:=((9921875:ℝ)/10000000)) (y:=1) (p:=50) (a:=43220) (b:=741)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

/-- Verified upper bound on the two-coordinate level arc I_(1/2). -/
theorem arc_upper : I ≤ (0.66394529375:ℝ) := by
  have h0 : area 2⁻¹=0 := by simp [area]
  change area 1 ≤ _
  linarith only [h0,begin_eq,end_eq,y1,t1,y2,t2,y3,t3,y4,t4,y5,t5,y6,t6,y7,t7,t8]

theorem arc_gap : I < -log κ/log 2 := by
  have he : κ^3 ≤ (0.62982:ℝ)^3 :=
    pow_le_pow_left₀ kappa_pos.le Cert.kappa_decimal.2 3
  have hr := log_lt_log (mul_pos (pow_pos kappa_pos 3) (by norm_num : (0:ℝ)<2^2))
    (show κ^3 * 2^2 < (1:ℝ) by linarith only [he])
  rw [log_mul (by have := kappa_pos; positivity) (by norm_num),log_pow,log_pow,log_one] at hr
  norm_num only [Nat.cast_ofNat] at hr
  apply lt_of_le_of_lt arc_upper
  rw [lt_div_iff₀ ltwo]
  linarith only [hr,ltwo]

theorem slope_gap : exp (I*log 2) < 1/κ := by
  rw [one_div,← exp_log kappa_pos,← exp_neg,exp_lt_exp]
  exact (lt_div_iff₀ ltwo).mp arc_gap
end E84.Arc
