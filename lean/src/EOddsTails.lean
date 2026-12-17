import EOddsBounds
/-! Rational proof hints for the endpoint estimates. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixA.Finish
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
theorem tail0 : T 0.96 ∈ Icc 5.4112438 5.4113059 ∧ T (-0.96) ∈ Icc 7.3549973 7.3550594 := by
  apply T_small (a:=1.018602917) (b:=1.018602918) (by norm_num) _ _ (by norm_num)
    (by norm_num [lo,hi]) (by norm_num [lo,hi]) (by norm_num [lo,hi])
    (by norm_num [lo,hi]) (by norm_num [lo,hi])
  · apply lowExp <;> norm_num [trial₄,trial]
  apply highExp <;> norm_num [trial₄,trial]

theorem tail2 : T 5.16 ∈ Icc 3.2232913 3.224467 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail3 : T 7.65 ∈ Icc 2.545317 2.5455796 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail4 : T 5.46 ∈ Icc 3.1256926 3.1266481 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail5 : T 8.58 ∈ Icc 2.3536618 2.3538284 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail6 : T 15.8 ∈ Icc 1.4567813 1.4567927 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail7 : T 7.6 ∈ Icc 2.5564083 2.5566776 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail8 : T 20.26 ∈ Icc 1.1695319 1.169535 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail9 : T 13.65 ∈ Icc 1.6483152 1.6483382 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail10 : T 5.6 ∈ Icc 3.0818777 3.0827474 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail11 : T 18.11 ∈ Icc 1.293115 1.2931207 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail12 : T 21.73 ∈ Icc 1.0973399 1.097342 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail13 : T 12.6 ∈ Icc 1.75993 1.7599631 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail14 : T 26.49 ∈ Icc 0.9132047 0.9132055 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail15 : T 20.975 ∈ Icc 1.1333131 1.1333157 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail16 : T 25.735 ∈ Icc 0.9382947 0.9382955 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail17 : T 7 ∈ Icc 2.6964979 2.6968693 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail18 : T 1.2 ∈ Icc 5.2263055 5.2264757 ∧ T (-1.2) ∈ Icc 7.672877 7.6730473 := by
  apply T_small (a:=1.02921873) (b:=1.029218731) (by norm_num) _ _ (by norm_num)
    (by norm_num [lo,hi]) (by norm_num [lo,hi]) (by norm_num [lo,hi])
    (by norm_num [lo,hi]) (by norm_num [lo,hi])
  · apply lowExp <;> norm_num [trial₄,trial]
  apply highExp <;> norm_num [trial₄,trial]

theorem tail20 : T 11.46 ∈ Icc 1.8980493 1.8980995 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail21 : T 13 ∈ Icc 1.7157947 1.7158234 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail22 : T 3.87 ∈ Icc 3.7092966 3.712455 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail23 : T 17.76 ∈ Icc 1.3156236 1.3156299 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail24 : T 3.5 ∈ Icc 3.8719736 3.8762902 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail25 : T 11.6 ∈ Icc 1.8800228 1.8800704 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail26 : T 9.16 ∈ Icc 2.2467947 2.2469227 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail27 : T 7.4 ∈ Icc 2.6016445 2.6019435 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail28 : T 16.01 ∈ Icc 1.4403052 1.4403159 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail29 : T 0.8 ∈ Icc 5.5404284 5.5404593 ∧ T (-0.8) ∈ Icc 7.1541461 7.1541771 := by
  apply T_small (a:=1.01288227) (b:=1.012882271) (by norm_num) _ _ (by norm_num)
    (by norm_num [lo,hi]) (by norm_num [lo,hi]) (by norm_num [lo,hi])
    (by norm_num [lo,hi]) (by norm_num [lo,hi])
  · apply lowExp <;> norm_num [trial₄,trial]
  apply highExp <;> norm_num [trial₄,trial]

theorem tail31 : T 24.41 ∈ Icc 0.9857181 0.9857192 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail32 : T 2.8 ∈ Icc 4.2141551 4.2222173 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail33 : T 9.45 ∈ Icc 2.1965906 2.1967034 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail34 : T 15.46 ∈ Icc 1.4842237 1.4842364 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail35 : T 1.05 ∈ Icc 5.340681 5.3407727 ∧ T (-1.05) ∈ Icc 7.4718026 7.4718943 := by
  apply T_small (a:=1.022294897) (b:=1.022294898) (by norm_num) _ _ (by norm_num)
    (by norm_num [lo,hi]) (by norm_num [lo,hi]) (by norm_num [lo,hi])
    (by norm_num [lo,hi]) (by norm_num [lo,hi])
  · apply lowExp <;> norm_num [trial₄,trial]
  apply highExp <;> norm_num [trial₄,trial]

theorem tail37 : T 10.3 ∈ Icc 2.0605422 2.0606213 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail38 : T 18.76 ∈ Icc 1.253205 1.2532097 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail39 : T 2.25 ∈ Icc 4.5245957 4.5285886 ∧ T (-2.25) ∈ Icc 9.3400092 9.3440021 := by
  apply T_small (a:=1.106553245) (b:=1.106553246) (by norm_num) _ _ (by norm_num)
    (by norm_num [lo,hi]) (by norm_num [lo,hi]) (by norm_num [lo,hi])
    (by norm_num [lo,hi]) (by norm_num [lo,hi])
  · apply lowExp <;> norm_num [trial₄,trial]
  apply highExp <;> norm_num [trial₄,trial]

theorem tail41 : T 22.11 ∈ Icc 1.0800541 1.0800561 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail42 : T 2.65 ∈ Icc 4.2939618 4.3032297 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail43 : T 11.61 ∈ Icc 1.8787472 1.8787947 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail44 : T 11.45 ∈ Icc 1.8993491 1.8993995 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail45 : T 20.41 ∈ Icc 1.1617507 1.1617537 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail46 : T 15.61 ∈ Icc 1.4719976 1.4720097 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail47 : T 11.4 ∈ Icc 1.9058727 1.9059241 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail48 : T 20.01 ∈ Icc 1.1827251 1.1827285 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail49 : T 3.2 ∈ Icc 4.012798 4.01841 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail50 : T 3.8 ∈ Icc 3.7391866 3.7425341 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail51 : T 17.23 ∈ Icc 1.3511618 1.3511692 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail52 : T 10.09 ∈ Icc 2.0927035 2.0927896 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail53 : T 10.4 ∈ Icc 2.0455424 2.0456183 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail54 : T 19.94 ∈ Icc 1.1864705 1.1864739 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail55 : T 1.27 ∈ Icc 5.1742678 5.1744912 ∧ T (-1.27) ∈ Icc 7.7695447 7.7697681 := by
  apply T_small (a:=1.032783929) (b:=1.03278393) (by norm_num) _ _ (by norm_num)
    (by norm_num [lo,hi]) (by norm_num [lo,hi]) (by norm_num [lo,hi])
    (by norm_num [lo,hi]) (by norm_num [lo,hi])
  · apply lowExp <;> norm_num [trial₄,trial]
  apply highExp <;> norm_num [trial₄,trial]

theorem tail57 : T 31.27 ∈ Icc 0.7804441 0.7804444 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail58 : T 8.5 ∈ Icc 2.3691216 2.3692945 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail59 : T 16.475 ∈ Icc 1.4050478 1.4050571 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail60 : T 21.785 ∈ Icc 1.0948051 1.0948072 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail61 : T 4.625 ∈ Icc 3.4109058 3.4126435 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail62 : T 17 ∈ Icc 1.3671572 1.3671651 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail63 : T 25.785 ∈ Icc 0.9365918 0.9365926 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail64 : T 8.625 ∈ Icc 2.3450451 2.3452082 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail65 : T 29.76 ∈ Icc 0.8181104 0.8181108 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail66 : T 8.325 ∈ Icc 2.4035828 2.4037707 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail67 : T 17.935 ∈ Icc 1.3042769 1.3042829 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail68 : T 17.055 ∈ Icc 1.3632997 1.3633074 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail69 : T 26.665 ∈ Icc 0.9075744 0.9075751 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail70 : T 22.54 ∈ Icc 1.0611167 1.0611185 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail71 : T 17.4 ∈ Icc 1.3395658 1.3395728 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail72 : T 26.94 ∈ Icc 0.8988619 0.8988626 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

theorem tail73 : T 8.27 ∈ Icc 2.4145995 2.4147924 := by
  apply T_cubic <;> norm_num [Cubic.A,Cubic.B,Cubic.C,Cubic.D]

end AppendixE.Odds
