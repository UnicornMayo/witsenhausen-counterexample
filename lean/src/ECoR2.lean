import EHeatBarriers
noncomputable section
namespace AppendixE.Barrier
open End.Heat
set_option maxHeartbeats 8200000
set_option maxRecDepth 9400
private def earlyR2 : Four := ⟨
  [10689250, -4102750, 930875, -26685, 260, 0, 0, 0],
  [104367150, -12554250, 2768025, -80055, 780, 0, 0, 0],
  [208740030, -13405410, 2743425, -80055, 780, 0, 0, 0],
  [115062130, -4953910, 906275, -26685, 260, 0, 0, 0]⟩

theorem R2_early : Early R2 12 (-7.5) 1.6 := by
  apply early_of earlyR2 29773872 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,earlyR2,Sign.read,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,early,
    residual,Q,Q',R2,p₂]
  ring
private def lateR2 : Four := ⟨
  [23563402500, 150548778000, 504107986200, 1052743654570, 663065421250, -556474678000, 6038380000, 39022400000],
  [129189714750, 643989226050, 2086176856545, 4260800534337, 1983845906430, -2060148933600, 114110244000, 117067200000],
  [207659502000, 885168530100, 2801655349290, 5611732610244, 1830903076710, -2450873833200, 210105348000, 117067200000],
  [102033189750, 391728082050, 1219586478945, 2403675730477, 510122591530, -947199577600, 102033484000, 39022400000]⟩

theorem R2_late : Late R2 12 (-7.5) 1.6 := by
  apply late_of lateR2 11165202000 (by norm_num) (by decide +kernel)
  intro d y
  simp only [Four.eval,lateR2,Sign.read,Int.cast_ofNat,Int.cast_neg,late,
    residual,Q,Q',R2,p₂,j,u]
  ring
end AppendixE.Barrier
