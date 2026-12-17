import EFitTile

/-! Exact rational corner witnesses for the early terminal policy. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real Set Stop
set_option maxHeartbeats 15000000
set_option maxRecDepth 17000

theorem zone0 {z w : ℝ} (hz : z ∈ Icc (((73/10):ℚ):ℝ) (((243/20):ℚ):ℝ)) (hw : w ∈ Icc (((54/25):ℚ):ℝ) (((697/200):ℚ):ℝ)) :
    Frame.legal false z w := by
  apply Frame.tile ⟨(389/40),(1129/400),(131/200),(62/125),false⟩ (x:=(73/10)) (y:=(243/20)) (r:=(54/25)) (s:=(697/200))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone1 {z w : ℝ} (hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ)) (hw : w ∈ Icc (((54/25):ℚ):ℝ) (((697/200):ℚ):ℝ)) :
    Frame.legal false z w := by
  apply Frame.tile ⟨(583/40),(1129/400),(143/200),(567/1000),false⟩ (x:=(243/20)) (y:=17) (r:=(54/25)) (s:=(697/200))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

theorem zone2 {z w : ℝ} (hz : z ∈ Icc (((73/10):ℚ):ℝ) ((17:ℚ):ℝ)) (hw : w ∈ Icc (((697/200):ℚ):ℝ) (((481/100):ℚ):ℝ)) :
    Frame.legal false z w := by
  apply Frame.tile ⟨(243/20),(1659/400),(729/1000),(291/500),false⟩ (x:=(73/10)) (y:=17) (r:=(697/200)) (s:=(481/100))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hz hw

#print axioms zone0
end AppendixE.Fit.Gauge
