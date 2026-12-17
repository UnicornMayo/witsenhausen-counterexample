import EFitTile

/-! Exact rational corner witnesses for the early terminal policy. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real Set Stop
set_option maxHeartbeats 15000000
set_option maxRecDepth 17000

theorem zone3 {z w : ℝ} (hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ)) (hw : w ∈ Icc (((54/25):ℚ):ℝ) (((1129/400):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(681/80),(1993/800),(641/1000),(479/1000),true⟩ (x:=(73/10)) (y:=(389/40)) (r:=(54/25)) (s:=(1129/400))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone4 {z w : ℝ} (hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ)) (hw : w ∈ Icc (((54/25):ℚ):ℝ) (((1129/400):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(175/16),(1993/800),(677/1000),(13/25),true⟩ (x:=(389/40)) (y:=(243/20)) (r:=(54/25)) (s:=(1129/400))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone5 {z w : ℝ} (hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ)) (hw : w ∈ Icc (((1129/400):ℚ):ℝ) (((697/200):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(681/80),(2523/800),(659/1000),(1/2),true⟩ (x:=(73/10)) (y:=(389/40)) (r:=(1129/400)) (s:=(697/200))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

#print axioms zone3
end AppendixE.Fit.Gauge
