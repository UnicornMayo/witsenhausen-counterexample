import EHeatBarriers
noncomputable section
namespace AppendixE.Barrier
open End.Heat
set_option maxHeartbeats 8200000
set_option maxRecDepth 9400
private def earlyL3 : Four := ⟨
  [52882550, -23195200, 3154400, -128641, 1861, 0, 0, 0],
  [368429070, -87364020, 9854340, -388383, 5583, 0, 0, 0],
  [578210490, -105142440, 10245480, -390843, 5583, 0, 0, 0],
  [262663970, -40973620, 3545540, -131101, 1861, 0, 0, 0]⟩

theorem L3_early : Early L3 8.9 (-9.1) 2.94 := by
  apply early_of earlyL3 119095488 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,earlyL3,Sign.read,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,early,
    residual,Q,Q',L3,p₃]
  ring
private def lateL3 : Four := ⟨
  [67735807500, 516024354000, 2105954541600, 2541053107510, -4372972631250, -5286214279000, 4612666340000, 946293200000],
  [591622634250, 2176456575150, 8705024223435, 10144846480191, -22620160226010, -12891856219800, 16165880292000, 2838879600000],
  [980037846000, 2804840088300, 11092184822070, 12666533637852, -32121402558270, -9925069602600, 18493761564000, 2838879600000],
  [456151019250, 1144407867150, 4493115140235, 5062740265171, -13874214963510, -2319427661800, 6940547612000, 946293200000]⟩

theorem L3_late : Late L3 8.9 (-9.1) 2.94 := by
  apply late_of lateL3 223304040000 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,lateL3,Sign.read,Int.cast_ofNat,Int.cast_neg,late,
    residual,Q,Q',L3,p₃,j,u]
  ring
end AppendixE.Barrier
