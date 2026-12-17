import EFitTile

/-! Exact rational corner witnesses for the early terminal policy. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real Set Stop
set_option maxHeartbeats 15000000
set_option maxRecDepth 17000

theorem zone12 {z w : ℝ} (hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ)) (hw : w ∈ Icc (((1659/400):ℚ):ℝ) (((481/100):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(175/16),(3583/800),(367/500),(587/1000),true⟩ (x:=(389/40)) (y:=(243/20)) (r:=(1659/400)) (s:=(481/100))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone13 {z w : ℝ} (hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ)) (hw : w ∈ Icc (((697/200):ℚ):ℝ) (((1659/400):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(583/40),(3053/800),(191/250),(313/500),true⟩ (x:=(243/20)) (y:=17) (r:=(697/200)) (s:=(1659/400))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone14 {z w : ℝ} (hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ)) (hw : w ∈ Icc (((1659/400):ℚ):ℝ) (((481/100):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(583/40),(3583/800),(391/500),(81/125),true⟩ (x:=(243/20)) (y:=17) (r:=(1659/400)) (s:=(481/100))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

#print axioms zone12
end AppendixE.Fit.Gauge
