import EOddsLogData
/-! Rational proof hints for the endpoint estimates. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixA.Finish
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
theorem test16 : Box (-0.96) 4.46 4.2645663 4.2680699 (-0.0859394) (-0.0859003) := by
  have he : E (-0.96) 4.46 ∈ Icc 0.797265126 0.797265127 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.2 _ he (c:=3.8719736) (d:=3.8762902) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show ((-0.96)+4.46 : ℝ) = 3.5 by norm_num]
  exact tail24

theorem test17 : Box (-15.8) 4.2 17.3249141 17.3254221 (-0.1131008) (-0.1130848) := by
  have he : E (-15.8) 4.2 ∈ Icc 9.99014843 9.990159572 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail6 _ he (c:=1.8800228) (d:=1.8800704) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (15.8-4.2 : ℝ) = 11.6 by norm_num]
  exact tail25

theorem test18 : Box 0.96 8.2 4.9838794 4.983966 (-0.124084) (-0.124081) := by
  have he : E 0.96 8.2 ∈ Icc 0.190199805 0.190199863 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.1 _ he (c:=2.2467947) (d:=2.2469227) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.96+8.2 : ℝ) = 9.16 by norm_num]
  exact tail26

theorem test19 : Box 7.4 8.61 2.5760744 2.576374 (-0.0852961) (-0.0852516) := by
  have he : E 7.4 8.61 ∈ Icc 0.017752882 0.017753069 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail27 _ he (c:=1.4403052) (d:=1.4403159) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7.4+8.61 : ℝ) = 16.01 by norm_num]
  exact tail28

theorem test20 : Box (-7.4) 8.2 18.5153443 18.5157361 (-0.1905894) (-0.1905871) := by
  have he : E (-7.4) 8.2 ∈ Icc 2.951755189 2.951755351 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail27 _ he (c:=7.1541461) (d:=7.1541771) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7.4-8.2 : ℝ) = (-0.8) by norm_num]
  exact tail29.2

theorem test21 : Box 15.8 8.61 1.4558115 1.4558231 (-0.0542265) (-0.0542208) := by
  have he : E 15.8 8.61 ∈ Icc 0.00098368 0.000983771 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail6 _ he (c:=0.9857181) (d:=0.9857192) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (15.8+8.61 : ℝ) = 24.41 by norm_num]
  exact tail31

theorem test22 : Box (-7) 4.2 6.9020364 6.920772 (-0.0953708) (-0.0948695) := by
  have he : E (-7) 4.2 ∈ Icc 2.277777053 2.277777096 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail17 _ he (c:=4.2141551) (d:=4.2222173) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7-4.2 : ℝ) = 2.8 by norm_num]
  exact tail32

theorem test23 : Box (-13.65) 4.2 13.6432999 13.6441169 (-0.1090694) (-0.1090428) := by
  have he : E (-13.65) 4.2 ∈ Icc 6.96153309 6.961537013 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail9 _ he (c:=2.1965906) (d:=2.1967034) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13.65-4.2 : ℝ) = 9.45 by norm_num]
  exact tail33

theorem test24 : Box 7 8.46 2.6633019 2.663674 (-0.0870762) (-0.0870247) := by
  have he : E 7 8.46 ∈ Icc 0.022365487 0.022365673 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail17 _ he (c:=1.4842237) (d:=1.4842364) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7+8.46 : ℝ) = 15.46 by norm_num]
  exact tail34

theorem test25 : Box (-7) 8.05 16.7772479 16.7778591 (-0.1842579) (-0.1842543) := by
  have he : E (-7) 8.05 ∈ Icc 2.606347936 2.606348024 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail17 _ he (c:=7.4718026) (d:=7.4718943) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7-8.05 : ℝ) = (-1.05) by norm_num]
  exact tail35.2

theorem test26 : Box 10.3 8.46 2.0513668 2.0514462 (-0.0719109) (-0.071892) := by
  have he : E 10.3 8.46 ∈ Icc 0.007321324 0.007321495 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail37 _ he (c:=1.253205) (d:=1.2532097) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (10.3+8.46 : ℝ) = 18.76 by norm_num]
  exact tail38

theorem test27 : Box (-10.3) 8.05 32.0660046 32.0962227 (-0.2081608) (-0.2079685) := by
  have he : E (-10.3) 8.05 ∈ Icc 7.542469686 7.542474683 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail37 _ he (c:=4.5245957) (d:=4.5285886) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (10.3-8.05 : ℝ) = 2.25 by norm_num]
  exact tail39.1

theorem test28 : Box 13.65 8.46 1.64577 1.6457932 (-0.0601866) (-0.0601779) := by
  have he : E 13.65 8.46 ∈ Icc 0.002356401 0.002356527 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail9 _ he (c:=1.0800541) (d:=1.0800561) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13.65+8.46 : ℝ) = 22.11 by norm_num]
  exact tail41

theorem test29 : Box (-7) 4.35 7.245047 7.2668769 (-0.0989973) (-0.0984518) := by
  have he : E (-7) 4.35 ∈ Icc 2.315324823 2.31532487 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail17 _ he (c:=4.2939618) (d:=4.3032297) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7-4.35 : ℝ) = 2.65 by norm_num]
  exact tail42

theorem test30 : Box 7 4.61 2.3586675 2.3590476 (-0.0677336) (-0.0676774) := by
  have he : E 7 4.61 ∈ Icc 0.179812223 0.179812286 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail17 _ he (c:=1.8787472) (d:=1.8787947) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7+4.61 : ℝ) = 11.61 by norm_num]
  exact tail43

theorem test31 : Box (-15.8) 4.35 18.8765214 18.8770979 (-0.1178632) (-0.1178467) := by
  have he : E (-15.8) 4.35 ∈ Icc 10.705411717 10.705425158 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail6 _ he (c:=1.8993491) (d:=1.8993995) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (15.8-4.35 : ℝ) = 11.45 by norm_num]
  exact tail44

theorem test32 : Box 15.8 4.61 1.4155529 1.4155647 (-0.0493678) (-0.0493619) := by
  have he : E 15.8 4.61 ∈ Icc 0.035487863 0.035488039 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail6 _ he (c:=1.1617507) (d:=1.1617537) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (15.8+4.61 : ℝ) = 20.41 by norm_num]
  exact tail45

theorem test33 : Box 7 8.61 2.6665054 2.6668774 (-0.0873816) (-0.0873302) := by
  have he : E 7 8.61 ∈ Icc 0.020374998 0.020375185 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail17 _ he (c:=1.4719976) (d:=1.4720097) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (7+8.61 : ℝ) = 15.61 by norm_num]
  exact tail46

theorem test34 : Box 11.4 8.61 1.9005775 1.9006292 (-0.0678004) (-0.0677859) := by
  have he : E 11.4 8.61 ∈ Icc 0.004476921 0.004477075 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail47 _ he (c:=1.1827251) (d:=1.1827285) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (11.4+8.61 : ℝ) = 20.01 by norm_num]
  exact tail48

theorem test35 : Box (-11.4) 8.2 42.0808108 42.1424364 (-0.2196205) (-0.2192738) := by
  have he : E (-11.4) 8.2 ∈ Icc 10.961612061 10.961626381 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail47 _ he (c:=4.012798) (d:=4.01841) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (11.4-8.2 : ℝ) = 3.2 by norm_num]
  exact tail49

theorem test36 : Box (-0.96) 4.76 4.4990746 4.5016913 (-0.0910556) (-0.0910249) := by
  have he : E (-0.96) 4.76 ∈ Icc 0.763098622 0.763098623 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.2 _ he (c:=3.7391866) (d:=3.7425341) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show ((-0.96)+4.76 : ℝ) = 3.8 by norm_num]
  exact tail50

theorem test37 : Box (-21.73) 4.5 43.9341414 43.9346608 (-0.1333807) (-0.1333674) := by
  have he : E (-21.73) 4.5 ∈ Icc 33.327972578 33.32817282 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail12 _ he (c:=1.3511618) (d:=1.3511692) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (21.73-4.5 : ℝ) = 17.23 by norm_num]
  exact tail51

theorem test38 : Box 0.96 9.13 5.1329928 5.1330666 (-0.1305158) (-0.1305132) := by
  have he : E 0.96 9.13 ∈ Icc 0.13295689 0.132956979 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail0.1 _ he (c:=2.0927035) (d:=2.0927896) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.96+9.13 : ℝ) = 10.09 by norm_num]
  exact tail52

theorem test39 : Box 10.4 9.54 2.04191 2.0419861 (-0.0722383) (-0.07222) := by
  have he : E 10.4 9.54 ∈ Icc 0.003061362 0.0030615 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail53 _ he (c:=1.1864705) (d:=1.1864739) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (10.4+9.54 : ℝ) = 19.94 by norm_num]
  exact tail54

theorem test40 : Box (-10.4) 9.13 41.5361731 41.5381665 (-0.2373019) (-0.237293) := by
  have he : E (-10.4) 9.13 ∈ Icc 8.422793945 8.422800848 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail53 _ he (c:=5.1742678) (d:=5.1744912) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (10.4-9.13 : ℝ) = 1.27 by norm_num]
  exact tail55.1

theorem test41 : Box 21.73 9.54 1.0973082 1.0973104 (-0.0420841) (-0.0420821) := by
  have he : E 21.73 9.54 ∈ Icc 0.000040564 0.000040582 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail12 _ he (c:=0.7804441) (d:=0.7804444) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (21.73+9.54 : ℝ) = 31.27 by norm_num]
  exact tail57

theorem test42 : Box (-13) 4.5 14.6880744 14.6893095 (-0.1167107) (-0.1166764) := by
  have he : E (-13) 4.5 ∈ Icc 6.924042149 6.924046008 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail21 _ he (c:=2.3691216) (d:=2.3692945) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13-4.5 : ℝ) = 8.5 by norm_num]
  exact tail58

theorem test43 : Box (-20.975) 4.5 39.7437356 39.7442185 (-0.1321552) (-0.1321427) := by
  have he : E (-20.975) 4.5 ∈ Icc 29.092996913 29.093146144 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail15 _ he (c:=1.4050478) (d:=1.4050571) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (20.975-4.5 : ℝ) = 16.475 by norm_num]
  exact tail59

theorem test44 : Box 13 8.785 1.7133677 1.7133966 (-0.0623522) (-0.0623422) := by
  have he : E 13 8.785 ∈ Icc 0.00221666 0.002216784 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail21 _ he (c:=1.0948051) (d:=1.0948072) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13+8.785 : ℝ) = 21.785 by norm_num]
  exact tail60

theorem test45 : Box (-13) 8.375 63.5954005 63.6288997 (-0.2347874) (-0.2346362) := by
  have he : E (-13) 8.375 ∈ Icc 19.147765378 19.147823184 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail21 _ he (c:=3.4109058) (d:=3.4126435) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13-8.375 : ℝ) = 4.625 by norm_num]
  exact tail61

theorem test46 : Box 17 8.785 1.366648 1.3666561 (-0.0513196) (-0.0513152) := by
  have he : E 17 8.785 ∈ Icc 0.000543548 0.000543618 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail62 _ he (c:=0.9365918) (d:=0.9365926) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (17+8.785 : ℝ) = 25.785 by norm_num]
  exact tail63

theorem test47 : Box (-17) 8.375 170.1160806 170.1303292 (-0.2560558) (-0.2560144) := by
  have he : E (-17) 8.375 ∈ Icc 73.125777288 73.126763886 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail62 _ he (c:=2.3450451) (d:=2.3452082) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (17-8.375 : ℝ) = 8.625 by norm_num]
  exact tail64

theorem test48 : Box 20.975 8.785 1.133203 1.1332058 (-0.0433358) (-0.0433335) := by
  have he : E 20.975 8.785 ∈ Icc 0.000134456 0.00013449 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail15 _ he (c:=0.8181104) (d:=0.8181108) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (20.975+8.785 : ℝ) = 29.76 by norm_num]
  exact tail65

theorem test49 : Box (-13) 4.675 15.9361511 15.9375709 (-0.1219453) (-0.1219094) := by
  have he : E (-13) 4.675 ∈ Icc 7.344025972 7.344030586 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail21 _ he (c:=2.4035828) (d:=2.4037707) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13-4.675 : ℝ) = 8.325 by norm_num]
  exact tail66

theorem test50 : Box 13 4.935 1.6542277 1.654257 (-0.0559767) (-0.0559663) := by
  have he : E 13 4.935 ∈ Icc 0.047203546 0.04720371 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail21 _ he (c:=1.3042769) (d:=1.3042829) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13+4.935 : ℝ) = 17.935 by norm_num]
  exact tail67

theorem test51 : Box (-21.73) 4.675 50.1314722 50.1321159 (-0.1395864) (-0.1395718) := by
  have he : E (-21.73) 4.675 ∈ Icc 37.577074395 37.5773327 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail12 _ he (c:=1.3632997) (d:=1.3633074) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (21.73-4.675 : ℝ) = 17.055 by norm_num]
  exact tail68

theorem test52 : Box 21.73 4.935 1.0896937 1.0896961 (-0.0407579) (-0.0407557) := by
  have he : E 21.73 4.935 ∈ Icc 0.008424617 0.008424793 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail12 _ he (c:=0.9075744) (d:=0.9075751) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (21.73+4.935 : ℝ) = 26.665 by norm_num]
  exact tail69

theorem test53 : Box 13 9.54 1.7145901 1.714619 (-0.0625678) (-0.0625579) := by
  have he : E 13 9.54 ∈ Icc 0.001135053 0.001135149 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail21 _ he (c:=1.0611167) (d:=1.0611185) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (13+9.54 : ℝ) = 22.54 by norm_num]
  exact tail70

theorem test54 : Box 17.4 9.54 1.3393754 1.3393825 (-0.0504586) (-0.0504545) := by
  have he : E 17.4 9.54 ∈ Icc 0.000211734 0.000211778 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply forward tail71 _ he (c:=0.8988619) (d:=0.8988626) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (17.4+9.54 : ℝ) = 26.94 by norm_num]
  exact tail72

theorem test55 : Box (-17.4) 9.13 260.7971264 260.8231064 (-0.2836009) (-0.2835518) := by
  have he : E (-17.4) 9.13 ∈ Icc 108.563221041 108.56530446 := by
    constructor
    · apply lowExp <;> norm_num [E,trial₄,trial]
    apply highExp <;> norm_num [E,trial₄,trial]
  apply certify (by norm_num) he _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply reverse tail71 _ he (c:=2.4145995) (d:=2.4147924) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (17.4-9.13 : ℝ) = 8.27 by norm_num]
  exact tail73

end AppendixE.Odds
