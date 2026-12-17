import EOddsTails
/-! Rational proof hints for the endpoint estimates. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixA.Finish
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
theorem test0 : Box 0.96 4.2 3.4828495 3.4836148 (-0.0770083) (-0.0769828) := by
  have he : E 0.96 4.2 ∈ Icc 0.598050547 0.598050549 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.1 _ he (c:=3.2232913) (d:=3.224467) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.96+4.2 : ℝ) = 5.16 by norm_num]
  exact tail2

theorem test1 : Box (-0.96) 8.61 6.550598 6.5507433 (-0.1428182) (-0.1428158) := by
  have he : E (-0.96) 8.61 ∈ Icc 0.315998429 0.315998452 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.2 _ he (c:=2.545317) (d:=2.5455796) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show ((-0.96)+8.61 : ℝ) = 7.65 by norm_num]
  exact tail3

theorem test2 : Box 0.96 4.5 3.656783 3.6573814 (-0.081615) (-0.0815952) := by
  have he : E 0.96 4.5 ∈ Icc 0.561131497 0.561131501 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.1 _ he (c:=3.1256926) (d:=3.1266481) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.96+4.5 : ℝ) = 5.46 by norm_num]
  exact tail4

theorem test3 : Box (-0.96) 9.54 6.8050059 6.8051072 (-0.1510145) (-0.1510127) := by
  have he : E (-0.96) 9.54 ∈ Icc 0.233658159 0.233658201 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.2 _ he (c:=2.3536618) (d:=2.3538284) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show ((-0.96)+9.54 : ℝ) = 8.58 by norm_num]
  exact tail5

theorem test4 : Box (-15.8) 8.2 117.1957079 117.2092416 (-0.2445413) (-0.244493) := by
  have he : E (-15.8) 8.2 ∈ Icc 46.413751918 46.414152053 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail6 _ he (c:=2.5564083) (d:=2.5566776) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (15.8-8.2 : ℝ) = 7.6 by norm_num]
  exact tail7

theorem test5 : Box 15.8 4.46 1.4098909 1.4099027 (-0.0488379) (-0.0488319) := by
  have he : E 15.8 4.46 ∈ Icc 0.040092974 0.040093145 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail6 _ he (c:=1.1695319) (d:=1.169535) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (15.8+4.46 : ℝ) = 20.26 by norm_num]
  exact tail8

theorem test6 : Box (-13.65) 8.05 66.7116206 66.7311855 (-0.2285882) (-0.2284938) := by
  have he : E (-13.65) 8.05 ∈ Icc 22.181269178 22.181350516 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail9 _ he (c:=3.0818777) (d:=3.0827474) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13.65-8.05 : ℝ) = 5.6 by norm_num]
  exact tail10

theorem test7 : Box 13.65 4.46 1.5722323 1.5722559 (-0.0526161) (-0.0526069) := by
  have he : E 13.65 4.46 ∈ Icc 0.058836474 0.058836626 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail9 _ he (c:=1.293115) (d:=1.2931207) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13.65+4.46 : ℝ) = 18.11 by norm_num]
  exact tail11

theorem test8 : Box (-21.73) 9.13 927.7111127 927.7856239 (-0.3014471) (-0.3013664) := by
  have he : E (-21.73) 9.13 ∈ Icc 527.753066749 527.785476705 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail12 _ he (c:=1.75993) (d:=1.7599631) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (21.73-9.13 : ℝ) = 12.6 by norm_num]
  exact tail13

theorem test9 : Box 21.73 4.76 1.0880732 1.0880755 (-0.04053) (-0.0405278) := by
  have he : E 21.73 4.76 ∈ Icc 0.010147244 0.010147424 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail12 _ he (c:=0.9132047) (d:=0.9132055) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (21.73+4.76 : ℝ) = 26.49 by norm_num]
  exact tail14

theorem test10 : Box (-20.975) 8.375 486.2580117 486.286567 (-0.2715612) (-0.2715051) := by
  have he : E (-20.975) 8.375 ∈ Icc 276.937905186 276.948920139 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail15 _ he (c:=1.75993) (d:=1.7599631) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (20.975-8.375 : ℝ) = 12.6 by norm_num]
  exact tail13

theorem test11 : Box 20.975 4.76 1.1223198 1.1223227 (-0.0415726) (-0.0415701) := by
  have he : E 20.975 4.76 ∈ Icc 0.011715998 0.011716181 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail15 _ he (c:=0.9382947) (d:=0.9382955) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (20.975+4.76 : ℝ) = 25.735 by norm_num]
  exact tail16

theorem test12 : Box (-7) 8.2 17.1667846 17.1675976 (-0.1874528) (-0.1874483) := by
  have he : E (-7) 8.2 ∈ Icc 2.588814331 2.588814416 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail17 _ he (c:=7.672877) (d:=7.6730473) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7-8.2 : ℝ) = (-1.2) by norm_num]
  exact tail18.2

theorem test13 : Box 7 4.46 2.3307382 2.3311194 (-0.0663719) (-0.0663152) := by
  have he : E 7 4.46 ∈ Icc 0.192697794 0.192697852 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail17 _ he (c:=1.8980493) (d:=1.8980995) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7+4.46 : ℝ) = 11.46 by norm_num]
  exact tail20

theorem test14 : Box (-13) 9.13 79.0296988 79.0987701 (-0.2574369) (-0.2572064) := by
  have he : E (-13) 9.13 ∈ Icc 21.768418898 21.768496803 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail21 _ he (c:=3.7092966) (d:=3.712455) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13-9.13 : ℝ) = 3.87 by norm_num]
  exact tail22

theorem test15 : Box 13 4.76 1.6454279 1.6454573 (-0.0552395) (-0.055229) := by
  have he : E 13 4.76 ∈ Icc 0.053485029 0.053485186 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail21 _ he (c:=1.3156236) (d:=1.3156299) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13+4.76 : ℝ) = 17.76 by norm_num]
  exact tail23

end AppendixE.Odds
