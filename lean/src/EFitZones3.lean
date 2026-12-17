import EFitTile

/-! Exact rational corner witnesses for the early terminal policy. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real Set Stop
set_option maxHeartbeats 15000000
set_option maxRecDepth 17000

theorem zone9 {z w : ℝ} (hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ)) (hw : w ∈ Icc (((697/200):ℚ):ℝ) (((1659/400):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(681/80),(3053/800),(339/500),(13/25),true⟩ (x:=(73/10)) (y:=(389/40)) (r:=(697/200)) (s:=(1659/400))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone10 {z w : ℝ} (hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ)) (hw : w ∈ Icc (((697/200):ℚ):ℝ) (((1659/400):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(175/16),(3053/800),(179/250),(283/500),true⟩ (x:=(389/40)) (y:=(243/20)) (r:=(697/200)) (s:=(1659/400))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone11 {z w : ℝ} (hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ)) (hw : w ∈ Icc (((1659/400):ℚ):ℝ) (((481/100):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(681/80),(3583/800),(139/200),(27/50),true⟩ (x:=(73/10)) (y:=(389/40)) (r:=(1659/400)) (s:=(481/100))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

#print axioms zone9
end AppendixE.Fit.Gauge
