import EHCScaled

/-! Once-only tail checks for the six heat outputs. The last two
scaled coefficients are bounded by the same number M in actual
units, measured before the final division by D^(k+1). -/
noncomputable section
namespace AppendixE.Lane.Temp
open Fit.Loop Series.Numeric Series.Numeric.Balanced
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

def caps (M : ℚ) : Caps := ⟨5/8,1/2,M/6^76,M/6^75⟩
def factor : ℕ → ℤ
  | 0 => 259
  | 1 => 2253
  | 2 => 20327
  | 3 => 184647
  | 4 => 1688239
  | _ => 15535030

theorem unit (k : ℕ) (hk : k < 6) :
    (caps 1).Heat 76 k (3/40) ((factor k:ℚ)/1000000) := by
  interval_cases k <;> decide +kernel

theorem scaled {M w : ℚ} {k : ℕ} (hk : k < 6) (hm : 0 ≤ M)
    (hw : (factor k:ℚ)/1000000*M ≤ w) :
    (caps M).Heat 76 k (3/40) w := by
  have hh := unit k hk
  have ht := hh.2.2.2.2
  have hv : 0 ≤ 1-(3:ℚ)/40-(caps 1).w 76 k := by linarith only [hh.2.2.2.1]
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hv)
  convert mul_le_mul_of_nonneg_right ht hm using 1 <;> dsimp only [caps,Caps.w] <;> ring

#print axioms scaled
end AppendixE.Lane.Temp
