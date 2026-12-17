import EHeatBarriers
noncomputable section
namespace AppendixE.Barrier
open End.Heat
set_option maxHeartbeats 8200000
set_option maxRecDepth 9400
private def earlyL2 : Four := ⟨
  [37367000, -15609000, 2983000, -114845, 1495, 0, 0, 0],
  [230623800, -52042200, 8998200, -344535, 4485, 0, 0, 0],
  [349146600, -57257400, 9047400, -344535, 4485, 0, 0, 0],
  [155889800, -20824200, 3032200, -114845, 1495, 0, 0, 0]⟩

theorem L2_early : Early L2 9 (-8) 2.3 := by
  apply early_of earlyL2 119095488 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,earlyL2,Sign.read,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,early,
    residual,Q,Q',L2,p₂]
  ring
private def lateL2 : Four := ⟨
  [48446767500, 301695186000, 988673774400, 1839200157590, 333584268750, -1897115011000, 543841060000, 224378800000],
  [221498858250, 1141089526350, 3697495275915, 6773575300719, 327064145910, -6340594678200, 2183495028000, 673136400000],
  [297657414000, 1377093494700, 4428969228630, 8029550128668, -346624514430, -6989844323400, 2735466876000, 673136400000],
  [124605323250, 537699154350, 1720147727115, 3095174985539, -340104391590, -2546364656200, 1095812908000, 224378800000]⟩

theorem L2_late : Late L2 9 (-8) 2.3 := by
  apply late_of lateL2 44660808000 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,lateL2,Sign.read,Int.cast_ofNat,Int.cast_neg,late,
    residual,Q,Q',L2,p₂,j,u]
  ring
end AppendixE.Barrier
