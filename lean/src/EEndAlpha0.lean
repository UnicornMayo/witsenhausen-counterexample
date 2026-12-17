import EEndAlphaRanges

/-! Rational endpoint tests for the predictor stiffness on successive
intervals of the nonnegative mean. Only the endpoint inequalities
are numerical inputs and each is proved by rational arithmetic. -/
noncomputable section
namespace AppendixE.End.Ref.Log
open Set
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem row0 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1.1) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.591 := by
    apply (width_mono (show |z| ≤ 1.1 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=1.1) (t:=3.31118) (by norm_num) (by norm_num)),(rhi (z:=(-1.1)) (t:=3.27952) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc ((-3.295):ℝ) (-2.179) := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-0)) (t:=3.29419) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-1.1)) (t:=3.27951) (by norm_num))]
  have log_left : -L (-z) ∈ Icc ((-0.869):ℝ) 0.191 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.03877 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.256) (2*3.27) := by
      constructor
      · have ht := low (-z)
        linarith only [ht]
      · exact hi (show -z ∈ Icc (-1.1) 0 from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-1.1)) (t:=3.27952) (by norm_num) (by norm_num)),(rhi (z:=(-(-1.1)-2*3.27)) (t:=3.24606) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=0) (t:=3.29419) (by norm_num) (by norm_num)),(rhi (z:=(-0-2*3.27)) (t:=3.24408) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=324.6) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=190.958) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have hg : right z ≤ 4.412 := by
    apply (right_strict.monotone hz.2).trans
    unfold right;linarith only [(rhi (z:=1.1) (t:=3.31118) (by norm_num) (by norm_num))]
  have log_right : -L z ∈ Icc ((-1.164):ℝ) 0.19 :=
    odds_right ⟨bounds.1,by linarith [hz.2]⟩ hw hg (by norm_num)
  have p_right : 0.03253 ≤ alpha z := by
    have hd : N z-z ∈ Icc (2*3.256) (2*3.279) := by
      constructor
      · have ht := low z
        linarith only [ht]
      · exact hi hz
          (by linarith only [(rhi (z:=0) (t:=3.29419) (by norm_num) (by norm_num)),(rhi (z:=(-0-2*3.279)) (t:=3.24407) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=1.1) (t:=3.31118) (by norm_num) (by norm_num)),(rhi (z:=(-1.1-2*3.279)) (t:=3.24482) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_right
    · apply tested (v:=387.526) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=196.773) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  linarith only [p_left,p_right]

end AppendixE.End.Ref.Log
