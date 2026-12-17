import ELossCheck
/-! Six rows of the final curvature table. All odds in each interval. -/
namespace AppendixE.Loss
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

theorem row1 {x : ℝ} (hx : x ∈ Set.Icc (-0.64) 2.4) :
    raw 5.8 20.02 6.52 5.17 x ≤ 0.975 := by
  apply test_endpoint hx <;> norm_num [test,upper,cubic]

#print axioms row1
theorem row2 {x : ℝ} (hx : x ∈ Set.Icc (2.4) 3.75) :
    raw 5.8 15.51 5.66 4.29 x ≤ 0.976 := by
  apply test_endpoint hx <;> norm_num [test,upper,cubic]

#print axioms row2
theorem row3 {x : ℝ} (hx : x ∈ Set.Icc (2.4) 4.5) :
    raw 6.1 17.17 6.55 4.43 x ≤ 0.833 := by
  apply test_endpoint hx <;> norm_num [test,upper,cubic]

#print axioms row3
theorem row4 {x : ℝ} (hx : x ∈ Set.Icc (-0.64) 4.3) :
    raw 6.4 33.57 14.24 7.72 x ≤ 0.971 := by
  apply test_endpoint hx <;> norm_num [test,upper,cubic]

#print axioms row4
theorem row5 {x : ℝ} (hx : x ∈ Set.Icc (4.3) 6.08) :
    raw 6.4 20.30 10.45 5.19 x ≤ 0.987 := by
  apply test_endpoint hx <;> norm_num [test,upper,cubic]

#print axioms row5
theorem row6 {x : ℝ} (hx : x ∈ Set.Icc (4.3) 6.75) :
    raw 6.75 28.76 15.77 6.16 x ≤ 0.903 := by
  apply test_endpoint hx <;> norm_num [test,upper,cubic]

#print axioms row6
end AppendixE.Loss
