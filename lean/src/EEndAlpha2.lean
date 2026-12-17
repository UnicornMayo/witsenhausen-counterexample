import EEndAlphaRanges

/-! Rational endpoint tests for the predictor stiffness on successive
intervals of the nonnegative mean. Only the endpoint inequalities
are numerical inputs and each is proved by rational arithmetic. -/
noncomputable section
namespace AppendixE.End.Ref.Log
open Set
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem row2 {z : ℝ} (hz : z ∈ Icc (2.65:ℝ) 5.25) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.642 := by
    apply (width_mono (show |z| ≤ 5.25 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=5.25) (t:=3.39425) (by norm_num) (by norm_num)),(rhi (z:=(-5.25)) (t:=3.24667) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc ((-0.613):ℝ) 2.004 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-2.65)) (t:=3.26298) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-5.25)) (t:=3.24666) (by norm_num))]
  have log_left : -L (-z) ∈ Icc ((-0.163):ℝ) 0.533 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.05548 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.256) (2*3.263) := by
      constructor
      · have ht := low (-z)
        linarith only [ht]
      · exact hi (show -z ∈ Icc (-5.25) (-2.65) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-5.25)) (t:=3.24667) (by norm_num) (by norm_num)),(rhi (z:=(-(-5.25)-2*3.263)) (t:=3.27739) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-2.65)) (t:=3.26298) (by norm_num) (by norm_num)),(rhi (z:=(-(-2.65)-2*3.263)) (t:=3.25347) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=222.812) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=157.281) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have hg : right z ≤ 8.645 := by
    apply (right_strict.monotone hz.2).trans
    unfold right;linarith only [(rhi (z:=5.25) (t:=3.39425) (by norm_num) (by norm_num))]
  have log_right : -L z ∈ Icc ((-2.297):ℝ) 0.19 :=
    odds_right ⟨bounds.1,by linarith [hz.2]⟩ hw hg (by norm_num)
  have p_right : 0.01579 ≤ alpha z := by
    have hd : N z-z ∈ Icc (2*3.294) (2*3.334) := by
      constructor
      · apply right_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=2.65) (t:=3.33885) (by norm_num)),(rlo (z:=(-2.65-2*3.294)) (t:=3.25059) (by norm_num))]
      · exact hi hz
          (by linarith only [(rhi (z:=2.65) (t:=3.33886) (by norm_num) (by norm_num)),(rhi (z:=(-2.65-2*3.334)) (t:=3.25103) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=5.25) (t:=3.39425) (by norm_num) (by norm_num)),(rhi (z:=(-5.25-2*3.334)) (t:=3.27273) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_right
    · apply tested (v:=820.014) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=236.058) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  linarith only [p_left,p_right]

theorem row3 {z : ℝ} (hz : z ∈ Icc (5.25:ℝ) 7.55) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.697 := by
    apply (width_mono (show |z| ≤ 7.55 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=7.55) (t:=3.45155) (by norm_num) (by norm_num)),(rhi (z:=(-7.55)) (t:=3.24463) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (2.003:ℝ) 4.306 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-5.25)) (t:=3.24667) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-7.55)) (t:=3.24462) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (0.16:ℝ) 1.154 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.06117 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.256) (2*3.278) := by
      constructor
      · have ht := low (-z)
        linarith only [ht]
      · exact hi (show -z ∈ Icc (-7.55) (-5.25) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-7.55)) (t:=3.24463) (by norm_num) (by norm_num)),(rhi (z:=(-(-7.55)-2*3.278)) (t:=3.30944) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-5.25)) (t:=3.24667) (by norm_num) (by norm_num)),(rhi (z:=(-(-5.25)-2*3.278)) (t:=3.27704) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=199.095) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=121.074) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have hg : right z ≤ 11.002 := by
    apply (right_strict.monotone hz.2).trans
    unfold right;linarith only [(rhi (z:=7.55) (t:=3.45155) (by norm_num) (by norm_num))]
  have log_right : -L z ∈ Icc ((-2.948):ℝ) 0.19 :=
    odds_right ⟨bounds.1,by linarith [hz.2]⟩ hw hg (by norm_num)
  have p_right : 0.00997 ≤ alpha z := by
    have hd : N z-z ∈ Icc (2*3.333) (2*3.379) := by
      constructor
      · apply right_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=5.25) (t:=3.39424) (by norm_num)),(rlo (z:=(-5.25-2*3.333)) (t:=3.2727) (by norm_num))]
      · exact hi hz
          (by linarith only [(rhi (z:=5.25) (t:=3.39425) (by norm_num) (by norm_num)),(rhi (z:=(-5.25-2*3.379)) (t:=3.27374) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=7.55) (t:=3.45155) (by norm_num) (by norm_num)),(rhi (z:=(-7.55-2*3.379)) (t:=3.30486) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_right
    · apply tested (v:=1321.965) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=274.589) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  linarith only [p_left,p_right]

theorem row4 {z : ℝ} (hz : z ∈ Icc (7.55:ℝ) 9.45) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.757 := by
    apply (width_mono (show |z| ≤ 9.45 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=9.45) (t:=3.50398) (by norm_num) (by norm_num)),(rhi (z:=(-9.45)) (t:=3.25179) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (4.305:ℝ) 6.199 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-7.55)) (t:=3.24463) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-9.45)) (t:=3.25178) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (0.371:ℝ) 1.676 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.06469 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.277) (2*3.298) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-7.55)) (t:=3.24462) (by norm_num)),(rlo (z:=(7.55-2*3.277)) (t:=3.30947) (by norm_num))]
      · exact hi (show -z ∈ Icc (-9.45) (-7.55) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-9.45)) (t:=3.25179) (by norm_num) (by norm_num)),(rhi (z:=(-(-9.45)-2*3.298)) (t:=3.34281) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-7.55)) (t:=3.24463) (by norm_num) (by norm_num)),(rhi (z:=(-(-7.55)-2*3.298)) (t:=3.30879) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=191.332) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=99.588) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have hg : right z ≤ 12.954 := by
    apply (right_strict.monotone hz.2).trans
    unfold right;linarith only [(rhi (z:=9.45) (t:=3.50398) (by norm_num) (by norm_num))]
  have log_right : -L z ∈ Icc ((-3.502):ℝ) 0.19 :=
    odds_right ⟨bounds.1,by linarith [hz.2]⟩ hw hg (by norm_num)
  have p_right : 0.00662 ≤ alpha z := by
    have hd : N z-z ∈ Icc (2*3.377) (2*3.423) := by
      constructor
      · apply right_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=7.55) (t:=3.45154) (by norm_num)),(rlo (z:=(-7.55-2*3.377)) (t:=3.30479) (by norm_num))]
      · exact hi hz
          (by linarith only [(rhi (z:=7.55) (t:=3.45155) (by norm_num) (by norm_num)),(rhi (z:=(-7.55-2*3.423)) (t:=3.30626) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=9.45) (t:=3.50398) (by norm_num) (by norm_num)),(rhi (z:=(-9.45-2*3.423)) (t:=3.33974) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_right
    · apply tested (v:=2027.636) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=318.967) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  linarith only [p_left,p_right]

end AppendixE.End.Ref.Log
