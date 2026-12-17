import EOddsTests
import EOddsRegions
import EOddsMoreData
/-! The six endpoint density certificates, valid at every point of the moving-cut box. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixA.Finish
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500

variable {e : Edge} {c : Cuts}

theorem density₁ (hz : R₁ e c) : Density c 0.2355 0.766996 0.25929 := by
  apply hz.width.certify (by norm_num) (by norm_num)
  ·
    apply sides (m:=7.4) (a:=(-0.96)) (b:=15.8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test0 test1 (z:=(-1.02816)) (u:=0.357664466)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test0 test19 (z:=(-0.149928624)) (u:=0.860769413)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test17 test19 (z:=4.63094016) (u:=102.611454231)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test17 test21 (z:=4.6032) (u:=99.804091675)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply share (by norm_num) (by norm_num) (by norm_num) _ _ hz.shared
    · apply joint_test test17 test5 (r:=6.656339226) (s:=0.441126925)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
    · apply joint_test test17 test5 (r:=1) (s:=1)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply sides (m:=(-7.4)) (a:=(-15.8)) (b:=0.96)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test5 test4 (z:=(-6.433104)) (u:=0.001607507)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test5 test20 (z:=(-4.66654788)) (u:=0.009404766)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test16 test20 (z:=(-1.280623848)) (u:=0.277863917)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test16 test18 (z:=(-0.453136)) (u:=0.635631683)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]

theorem density₂ (hz : R₂ e c) : Density c 0.20502 0.709335 0.24381 := by
  apply hz.width.certify (by norm_num) (by norm_num)
  ·
    apply sides (m:=10.3) (a:=7) (b:=13.65)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test22 test24 (z:=1.6464) (u:=5.188269166)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test22 test26 (z:=1.81599195) (u:=6.147172184)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test23 test26 (z:=3.85134747) (u:=47.056638368)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test23 test28 (z:=3.8808) (u:=48.46319371)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply share (by norm_num) (by norm_num) (by norm_num) _ _ hz.shared
    · apply joint_test test23 test7 (r:=2.065374396) (s:=0.70480375)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
    · apply joint_test test23 test7 (r:=1) (s:=1)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply sides (m:=(-10.3)) (a:=(-13.65)) (b:=(-7))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test7 test6 (z:=(-5.665984)) (u:=0.003461809)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test7 test27 (z:=(-4.999403345)) (u:=0.00674205)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test13 test27 (z:=(-3.81362219)) (u:=0.02206819)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test13 test25 (z:=(-3.293264)) (u:=0.037132537)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]

theorem density₃ (hz : R₃ e c) : Density c 0.19389 0.759414 0.22813 := by
  apply hz.width.certify (by norm_num) (by norm_num)
  ·
    apply sides (m:=11.4) (a:=7) (b:=15.8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test29 test33 (z:=1.6791) (u:=5.360729999)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test29 test34 (z:=1.91073624) (u:=6.758064335)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test31 test34 (z:=4.76609424) (u:=117.460816597)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test31 test21 (z:=4.7415) (u:=114.607167307)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply share (by norm_num) (by norm_num) (by norm_num) _ _ hz.shared
    · apply joint_test test31 test32 (r:=2.821295519) (s:=0.64766304)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
    · apply joint_test test31 test32 (r:=1) (s:=1)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply sides (m:=(-11.4)) (a:=(-15.8)) (b:=(-7))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test32 test4 (z:=(-6.677124)) (u:=0.001259443)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test32 test35 (z:=(-5.70598108)) (u:=0.003326081)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test30 test35 (z:=(-4.16032048)) (u:=0.015602648)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test30 test12 (z:=(-3.431684)) (u:=0.032332535)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]

theorem density₄ (hz : R₄ e c) : Density c 0.22063 0.941818 0.27965 := by
  apply hz.width.certify (by norm_num) (by norm_num)
  ·
    apply sides (m:=10.4) (a:=(-0.96)) (b:=21.73)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test2 test3 (z:=(-1.1556)) (u:=0.314868571)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test2 test39 (z:=0.153235584) (u:=1.165599544)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test37 test39 (z:=7.467609993) (u:=1750.531496876)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test37 test41 (z:=7.0128) (u:=1110.816054578)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply share (by norm_num) (by norm_num) (by norm_num) _ _ hz.shared
    · apply joint_test test37 test9 (r:=20.623058235) (s:=0.398688142)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
    · apply joint_test test37 test9 (r:=1) (s:=1)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply sides (m:=(-10.4)) (a:=(-21.73)) (b:=0.96)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test9 test8 (z:=(-9.181088)) (u:=0.000102983)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test9 test40 (z:=(-6.244163922)) (u:=0.00194181)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test36 test40 (z:=(-1.763449152)) (u:=0.17145251)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test36 test38 (z:=(-0.540736)) (u:=0.582319509)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]

theorem density₅ (hz : R₅ e c) : Density c 0.16101 0.916173 0.21731 := by
  apply hz.width.certify (by norm_num) (by norm_num)
  ·
    apply sides (m:=17) (a:=13) (b:=20.975)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test42 test44 (z:=3.87) (u:=47.942604975)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test42 test46 (z:=3.9098832) (u:=49.893361513)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test43 test46 (z:=6.88595076) (u:=978.47711242)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test43 test48 (z:=6.741) (u:=846.442940306)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply share (by norm_num) (by norm_num) (by norm_num) _ _ hz.shared
    · apply joint_test test43 test11 (r:=2.868926003) (s:=0.717830689)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
    · apply joint_test test43 test11 (r:=1) (s:=1)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply sides (m:=(-17)) (a:=(-20.975)) (b:=(-13))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test11 test10 (z:=(-8.893584)) (u:=0.000137283)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test11 test47 (z:=(-7.8756274425)) (u:=0.000379919)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test15 test47 (z:=(-6.71703)) (u:=0.001210174)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test15 test45 (z:=(-5.856704)) (u:=0.002860722)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]

theorem density₆ (hz : R₆ e c) : Density c 0.15117 0.937637 0.22561 := by
  apply hz.width.certify (by norm_num) (by norm_num)
  ·
    apply sides (m:=17.4) (a:=13) (b:=21.73)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test49 test53 (z:=3.987775) (u:=53.93502877)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test49 test54 (z:=4.02417092) (u:=55.934214723)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test51 test54 (z:=7.446602336) (u:=1714.139256664)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test51 test41 (z:=7.252795) (u:=1412.127242169)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply share (by norm_num) (by norm_num) (by norm_num) _ _ hz.shared
    · apply joint_test test51 test52 (r:=3.382412852) (s:=0.700614648)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
    · apply joint_test test51 test52 (r:=1) (s:=1)
        (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
      · apply highExp <;> norm_num [trial₄,trial]
      apply highExp <;> norm_num [trial₄,trial]
  ·
    apply sides (m:=(-17.4)) (a:=(-21.73)) (b:=(-13))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _
      (by constructor <;> linarith only [hz.shared.1,hz.shared.2])
    · apply major_test test52 test8 (z:=(-9.553173)) (u:=0.000070987)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test52 test55 (z:=(-8.373105543)) (u:=0.000231019)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test50 test55 (z:=(-7.10479656)) (u:=0.000821197)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
    · apply major_test test50 test14 (z:=(-6.106569)) (u:=0.002228242)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
      apply highExp <;> norm_num [trial₄,trial]
theorem densities (he : Physical e) (hc : e.Box c) :
    (R₁ e c ∧ Density c 0.2355 0.766996 0.25929) ∨
    (R₂ e c ∧ Density c 0.20502 0.709335 0.24381) ∨
    (R₃ e c ∧ Density c 0.19389 0.759414 0.22813) ∨
    (R₄ e c ∧ Density c 0.22063 0.941818 0.27965) ∨
    (R₅ e c ∧ Density c 0.16101 0.916173 0.21731) ∨
    (R₆ e c ∧ Density c 0.15117 0.937637 0.22561) := by
  rcases (physical he hc).2.2 with (h|h|h)|(h|h|h)
  · left; exact ⟨h,density₁ h⟩
  · right; left; exact ⟨h,density₂ h⟩
  · right; right; left; exact ⟨h,density₃ h⟩
  · right; right; right; left; exact ⟨h,density₄ h⟩
  · right; right; right; right; left; exact ⟨h,density₅ h⟩
  · right; right; right; right; right; exact ⟨h,density₆ h⟩

#print axioms densities
end AppendixE.Odds
