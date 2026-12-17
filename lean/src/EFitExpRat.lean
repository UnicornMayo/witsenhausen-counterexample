import EFitStripScalar
import Mathlib.Data.Rat.Floor

/-! Directed elementary exponential enclosure using only rational data. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 6600

def e6 (x : ℚ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720
def up (x : ℚ) :=
  let n := ⌈x⌉₊
  (2718282/1000000:ℚ)^n / e6 (n-x)

theorem up_bound (x : ℚ) : exp x ≤ (up x : ℝ) := by
  have h : (0:ℝ) ≤ (↑⌈x⌉₊:ℝ)-↑x := sub_nonneg.mpr (by exact_mod_cast Nat.le_ceil x)
  unfold up e6
  push_cast
  have hp : 0 < (1:ℝ)+(↑⌈x⌉₊-↑x)+(↑⌈x⌉₊-↑x)^2/2+(↑⌈x⌉₊-↑x)^3/6+
      (↑⌈x⌉₊-↑x)^4/24+(↑⌈x⌉₊-↑x)^5/120+(↑⌈x⌉₊-↑x)^6/720 := by positivity
  rw [le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (Scalar.E6 _ h) (exp_pos _).le).trans ?_
  rw [←exp_add,add_sub_cancel,show (↑⌈x⌉₊:ℝ)=↑⌈x⌉₊*1 by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _

#print axioms up_bound
end AppendixE.Fit.GT
