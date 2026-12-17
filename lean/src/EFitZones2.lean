import EFitTile

/-! Exact rational corner witnesses for the early terminal policy. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real Set Stop
set_option maxHeartbeats 15000000
set_option maxRecDepth 17000

theorem zone6 {z w : ℝ} (hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ)) (hw : w ∈ Icc (((1129/400):ℚ):ℝ) (((697/200):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(175/16),(2523/800),(697/1000),(543/1000),true⟩ (x:=(389/40)) (y:=(243/20)) (r:=(1129/400)) (s:=(697/200))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone7 {z w : ℝ} (hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ)) (hw : w ∈ Icc (((54/25):ℚ):ℝ) (((1129/400):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(583/40),(1993/800),(181/250),(577/1000),true⟩ (x:=(243/20)) (y:=17) (r:=(54/25)) (s:=(1129/400))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone8 {z w : ℝ} (hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ)) (hw : w ∈ Icc (((1129/400):ℚ):ℝ) (((697/200):ℚ):ℝ)) :
    Frame.legal true z w := by
  apply Frame.tile ⟨(583/40),(2523/800),(149/200),(301/500),true⟩ (x:=(243/20)) (y:=17) (r:=(1129/400)) (s:=(697/200))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

#print axioms zone6
end AppendixE.Fit.Gauge
