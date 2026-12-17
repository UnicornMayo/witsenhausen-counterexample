import EEndAlphaRanges

/-! Rational endpoint tests for the predictor stiffness on successive
intervals of the nonnegative mean. Only the endpoint inequalities
are numerical inputs and each is proved by rational arithmetic. -/
noncomputable section
namespace AppendixE.End.Ref.Log
open Set
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem row5 {z : ℝ} (hz : z ∈ Icc (9.45:ℝ) 11.15) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.82 := by
    apply (width_mono (show |z| ≤ 11.15 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=11.15) (t:=3.55431) (by norm_num) (by norm_num)),(rhi (z:=(-11.15)) (t:=3.26484) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (6.198:ℝ) 7.886 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-9.45)) (t:=3.25179) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-11.15)) (t:=3.26483) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (0.715:ℝ) 2.152 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.07121 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.297) (2*3.322) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-9.45)) (t:=3.25178) (by norm_num)),(rlo (z:=(9.45-2*3.297)) (t:=3.34284) (by norm_num))]
      · exact hi (show -z ∈ Icc (-11.15) (-9.45) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-11.15)) (t:=3.26484) (by norm_num) (by norm_num)),(rhi (z:=(-(-11.15)-2*3.322)) (t:=3.37732) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-9.45)) (t:=3.25179) (by norm_num) (by norm_num)),(rhi (z:=(-(-9.45)-2*3.322)) (t:=3.34187) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=174.403) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=84.979) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have p_right := (nominal_signs (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact bounds.2)).1
  linarith only [p_left,p_right]

theorem row6 {z : ℝ} (hz : z ∈ Icc (11.15:ℝ) 14.5) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 6.97 := by
    apply (width_mono (show |z| ≤ 14.5 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=14.5) (t:=3.66156) (by norm_num) (by norm_num)),(rhi (z:=(-14.5)) (t:=3.30792) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (7.885:ℝ) 11.193 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-11.15)) (t:=3.26484) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-14.5)) (t:=3.30791) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (1.13:ℝ) 3.121 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.07125 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.321) (2*3.383) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-11.15)) (t:=3.26483) (by norm_num)),(rlo (z:=(11.15-2*3.321)) (t:=3.37736) (by norm_num))]
      · exact hi (show -z ∈ Icc (-14.5) (-11.15) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-14.5)) (t:=3.30792) (by norm_num) (by norm_num)),(rhi (z:=(-(-14.5)-2*3.383)) (t:=3.45644) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-11.15)) (t:=3.26484) (by norm_num) (by norm_num)),(rhi (z:=(-(-11.15)-2*3.383)) (t:=3.37463) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=173.881) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=64.217) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have p_right := (nominal_signs (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact bounds.2)).1
  linarith only [p_left,p_right]

theorem row7 {z : ℝ} (hz : z ∈ Icc (14.5:ℝ) 19.35) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 7.239 := by
    apply (width_mono (show |z| ≤ 19.35 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=19.35) (t:=3.83193) (by norm_num) (by norm_num)),(rhi (z:=(-19.35)) (t:=3.40609) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (11.192:ℝ) 15.944 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-14.5)) (t:=3.30792) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-19.35)) (t:=3.40608) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (1.946:ℝ) 4.617 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.07115 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.382) (2*3.5) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-14.5)) (t:=3.30791) (by norm_num)),(rlo (z:=(14.5-2*3.382)) (t:=3.45648) (by norm_num))]
      · exact hi (show -z ∈ Icc (-19.35) (-14.5) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-19.35)) (t:=3.40609) (by norm_num) (by norm_num)),(rhi (z:=(-(-19.35)-2*3.5)) (t:=3.59158) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-14.5)) (t:=3.30792) (by norm_num) (by norm_num)),(rhi (z:=(-(-14.5)-2*3.5)) (t:=3.45023) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=172.953) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=45.459) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have p_right := (nominal_signs (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact bounds.2)).1
  linarith only [p_left,p_right]

theorem row8 {z : ℝ} (hz : z ∈ Icc (19.35:ℝ) 24.25) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 7.557 := by
    apply (width_mono (show |z| ≤ 24.25 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=24.25) (t:=4.01745) (by norm_num) (by norm_num)),(rhi (z:=(-24.25)) (t:=3.53919) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (15.943:ℝ) 20.711 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-19.35)) (t:=3.40609) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-24.25)) (t:=3.53918) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (3.13:ℝ) 6.261 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.07287 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.498) (2*3.643) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-19.35)) (t:=3.40608) (by norm_num)),(rlo (z:=(19.35-2*3.498)) (t:=3.59169) (by norm_num))]
      · exact hi (show -z ∈ Icc (-24.25) (-19.35) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-24.25)) (t:=3.53919) (by norm_num) (by norm_num)),(rhi (z:=(-(-24.25)-2*3.643)) (t:=3.74617) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-19.35)) (t:=3.40609) (by norm_num) (by norm_num)),(rhi (z:=(-(-19.35)-2*3.643)) (t:=3.58257) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=159.442) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=33.296) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have p_right := (nominal_signs (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact bounds.2)).1
  linarith only [p_left,p_right]

theorem row9 {z : ℝ} (hz : z ∈ Icc (24.25:ℝ) 25.85) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 7.669 := by
    apply (width_mono (show |z| ≤ 25.85 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=25.85) (t:=4.08028) (by norm_num) (by norm_num)),(rhi (z:=(-25.85)) (t:=3.58842) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (20.71:ℝ) 22.262 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-24.25)) (t:=3.53919) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-25.85)) (t:=3.58841) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (4.35:ℝ) 6.83 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.07195 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.642) (2*3.695) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-24.25)) (t:=3.53918) (by norm_num)),(rlo (z:=(24.25-2*3.642)) (t:=3.74624) (by norm_num))]
      · exact hi (show -z ∈ Icc (-25.85) (-24.25) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-25.85)) (t:=3.58842) (by norm_num) (by norm_num)),(rhi (z:=(-(-25.85)-2*3.695)) (t:=3.79954) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-24.25)) (t:=3.53919) (by norm_num) (by norm_num)),(rhi (z:=(-(-24.25)-2*3.695)) (t:=3.74252) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=104.814) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=30.317) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have p_right := (nominal_signs (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact bounds.2)).1
  linarith only [p_left,p_right]

theorem row10 {z : ℝ} (hz : z ∈ Icc (25.85:ℝ) 26) : 0.07112 ≤ alpha z+alpha (-z) := by
  have bounds : z ∈ Icc (0:ℝ) 26 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw : width z ≤ 7.68 := by
    apply (width_mono (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact hz.2)).trans
    unfold width
    linarith only [(rhi (z:=26) (t:=4.08621) (by norm_num) (by norm_num)),(rhi (z:=(-26)) (t:=3.59316) (by norm_num) (by norm_num))]
  have hp : left z ∈ Icc (22.261:ℝ) 22.407 := by
    refine ⟨le_trans ?_ (left_strict.monotone hz.1),(left_strict.monotone hz.2).trans ?_⟩
    · unfold left;linarith only [(rhi (z:=(-25.85)) (t:=3.58842) (by norm_num) (by norm_num))]
    unfold left;linarith only [(rlo (z:=(-26)) (t:=3.59315) (by norm_num))]
  have log_left : -L (-z) ∈ Icc (4.751:ℝ) 6.884 :=
    odds_left bounds hw hp (by norm_num [Layer])
  have p_left : 0.09116 ≤ alpha (-z) := by
    have hd : N (-z)-(-z) ∈ Icc (2*3.694) (2*3.7) := by
      constructor
      · apply left_low hz.1 (by norm_num) (by norm_num)
        linarith only [(rlo (z:=(-25.85)) (t:=3.58841) (by norm_num)),(rlo (z:=(25.85-2*3.694)) (t:=3.7996) (by norm_num))]
      · exact hi (show -z ∈ Icc (-26) (-25.85) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
          (by linarith only [(rhi (z:=(-26)) (t:=3.59316) (by norm_num) (by norm_num)),(rhi (z:=(-(-26)-2*3.7)) (t:=3.80461) (by norm_num) (by norm_num))])
          (by linarith only [(rhi (z:=(-25.85)) (t:=3.58842) (by norm_num) (by norm_num)),(rhi (z:=(-(-25.85)-2*3.7)) (t:=3.79918) (by norm_num) (by norm_num))])
    apply Heat.Support.certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd log_left
    · apply tested (v:=87.363) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
    · apply tested (v:=30.06) <;> norm_num [AppendixA.Finish.trial,Heat.Support.poly]
  have p_right := (nominal_signs (show |z| ≤ 26 by rw [abs_of_nonneg bounds.1];exact bounds.2)).1
  linarith only [p_left,p_right]

end AppendixE.End.Ref.Log
