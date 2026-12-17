import EOddsWidths
import EOddsLogData

/-! The eight logarithmic comparisons required for the six rows. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixA.Finish
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem lower₁ : -0.64 < log (I (-(-0.96)) 4.2 / I (-0.96) 8.61) := by
  have h := test0
  rw [←neg_neg (0.96:ℝ)] at h
  apply low h test1 (t:=0.528) _ (by norm_num) (by norm_num)
  apply highExp <;> norm_num [trial₄,trial]

theorem lower₂ : -0.64 < log (I (-(-0.96)) 4.5 / I (-0.96) 9.54) := by
  have h := test2
  rw [←neg_neg (0.96:ℝ)] at h
  apply low h test3 (t:=0.528) _ (by norm_num) (by norm_num)
  apply highExp <;> norm_num [trial₄,trial]

theorem upper₁ : log (I (-15.8) 8.2 / I 15.8 4.46) < 4.5 := by
  apply high test4 test5 (t:=90) _ (by norm_num) (by norm_num)
  apply lowExp <;> norm_num [trial₄,trial]
theorem upper₁ₐ : log (I (-13.65) 8.05 / I 13.65 4.46) < 3.75 := by
  apply high test6 test7 (t:=42.5) _ (by norm_num) (by norm_num)
  apply lowExp <;> norm_num [trial₄,trial]
theorem upper₂ : log (I (-21.73) 9.13 / I 21.73 4.76) < 6.75 := by
  apply high test8 test9 (t:=854) _ (by norm_num) (by norm_num)
  apply lowExp <;> norm_num [trial₄,trial]
theorem upper₂ₐ : log (I (-20.975) 8.375 / I 20.975 4.76) < 6.08 := by
  apply high test10 test11 (t:=437) _ (by norm_num) (by norm_num)
  apply lowExp <;> norm_num [trial₄,trial]
theorem locate₁ : log (I (-7) 8.2 / I 7 4.46) < 2.4 := by
  apply high test12 test13 (t:=11) _ (by norm_num) (by norm_num)
  apply lowExp <;> norm_num [trial₄,trial]
theorem locate₂ : log (I (-13) 9.13 / I 13 4.76) < 4.3 := by
  apply high test14 test15 (t:=73) _ (by norm_num) (by norm_num)
  apply lowExp <;> norm_num [trial₄,trial]

#print axioms upper₂
end AppendixE.Odds
