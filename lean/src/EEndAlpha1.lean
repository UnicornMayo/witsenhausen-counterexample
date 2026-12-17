import EEndAlphaRanges

/-! Rational endpoint tests for the predictor stiffness on successive
intervals of the nonnegative mean. Only the endpoint inequalities
are numerical inputs and each is proved by rational arithmetic. -/
noncomputable section
namespace AppendixE.End.Ref.Log
open Set
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem row1 {z : ℝ} (hz : z ∈ Icc (1.1:ℝ) 2.65) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.603 := by
    apply (width_mono (show |z| ≤ 2.65 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=2.65) (t:=3.33886) (by norm_num) (by norm_num)),(rhi (z:=(-2.65)) (t:=3.26298) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc ((-2.18):ℝ) (-0.612) := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-1.1)) (t:=3.27952) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-2.65)) (t:=3.26297) (by norm_num))]
  have log_left : -L (-z) ∈ Icc ((-0.576):ℝ) 0.191 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.04555 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.256) (2*3.264) := by
      constructor
      · have ht := low (-z)
        linarith only [ht]
      · exact hi (show -z ∈ Icc (-2.65) (-1.1) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-2.65)) (t:=3.26298) (by norm_num) (by norm_num)),(rhi (z:=(-(-2.65)-2*3.264)) (t:=3.25346) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-1.1)) (t:=3.27952) (by norm_num) (by norm_num)),(rhi (z:=(-(-1.1)-2*3.264)) (t:=3.2461) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=274.872) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=187.248) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have hg : right z ≤ 5.989 := by
    apply (right_strict.monotone hz.2).trans
    unfold right;linarith only [(rhi (z:=2.65) (t:=3.33886) (by norm_num) (by norm_num))]
  have log_right : -L z ∈ Icc ((-1.582):ℝ) 0.19 :=
    odds_right ⟨bounds.1,by linarith [hz.2]⟩ hw hg (by norm_num)
  have p_right : 0.02566 ≤ alpha z := by
    have hd : N z-z ∈ Icc (2*3.277) (2*3.295) := by
      constructor
      · apply right_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=1.1) (t:=3.31117) (by norm_num)),(rlo (z:=(-1.1-2*3.277)) (t:=3.24481) (by norm_num))]
      · exact hi hz
          (by linarith only [(rhi (z:=1.1) (t:=3.31118) (by norm_num) (by norm_num)),(rhi (z:=(-1.1-2*3.295)) (t:=3.24489) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=2.65) (t:=3.33886) (by norm_num) (by norm_num)),(rhi (z:=(-2.65-2*3.295)) (t:=3.25061) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_right
    · apply tested (v:=503.577) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=207.409) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  linarith only [p_left,p_right]

end AppendixE.End.Ref.Log
