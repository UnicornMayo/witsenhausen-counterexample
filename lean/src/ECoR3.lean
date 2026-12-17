import EHeatBarriers
noncomputable section
namespace AppendixE.Barrier
open End.Heat
set_option maxHeartbeats 8200000
set_option maxRecDepth 9400
private def earlyR3 : Four := ⟨
  [280722750, -167544000, 32389500, -415525, 8525, 0, 0, 0],
  [5962301550, -417429900, 94474800, -1283475, 25575, 0, 0, 0],
  [16418130570, -350382600, 89965620, -1320375, 25575, 0, 0, 0],
  [12314566986, -130270572, 27880320, -452425, 8525, 0, 0, 0]⟩

theorem R3_early : Early R3 24 (-4.8) 2.7 := by
  apply early_of earlyR3 595477440 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,earlyR3,Sign.read,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,early,
    residual,Q,Q',R3,p₃]
  ring
private def lateR3 : Four := ⟨
  [862043287500, 6505251570000, 24163081128000, 55412278874550, 52476314448750, -2815779795000, 411837700000, 829226000000],
  [7189258646250, 35145800160750, 118948235643675, 260278587873855, 179688657388950, -28018548099000, 875531460000, 2487678000000],
  [15561323910000, 60943259803500, 194348085060150, 407608627608540, 184970147710050, -56445305157000, 515549820000, 2487678000000],
  [10216646327250, 34705462683150, 106530909808635, 214961753869011, 50496255127770, -31242536853000, 51856060000, 829226000000]⟩

theorem R3_late : Late R3 24 (-4.8) 2.7 := by
  apply late_of lateR3 223304040000 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,lateR3,Sign.read,Int.cast_ofNat,Int.cast_neg,late,
    residual,Q,Q',R3,p₃,j,u]
  ring
end AppendixE.Barrier
