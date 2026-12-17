import ESeriesHeatCenter
import ESeriesHeatErfc

/-! Semantic enclosure for heat(d,L) at all orders. The bounds on
the switch jets and center coefficients are ordinary inequalities
over reals, allowing either exact values or independently checked
polynomial and interval estimates as inputs. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {a b A₀ B₀ D d L ℓ : ℝ} {n k : ℕ}

def tailCost (A₀ B₀ t p : ℝ) (n k : ℕ) :=
  √(π/2)*wait (U A₀ n k) (W B₀ n k) (p*μ (n-1+k)) (t*μ (n+k))

theorem Small.upper (h : Small a b A₀ B₀ n k) {t p : ℝ}
    (ht : |P a b n| ≤ t) (hp : |P a b (n-1)| ≤ p) :
    √(π/2)*tail a b A₀ B₀ n k ≤ tailCost A₀ B₀ t p n k := by
  have h₁ := (abs_nonneg _).trans h.shift
  have h₂ := (abs_nonneg _).trans h.var
  have hu : 0 ≤ U A₀ n k := by unfold U;positivity
  have hw : 0 ≤ W B₀ n k := by unfold W;positivity
  have h₃ : 0 ≤ 1-U A₀ n k-W B₀ n k := by linarith only [h.contraction]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (mu_nn _))
      (add_nonneg hu hw))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (mu_nn _)) hw)) h₃)
    (by positivity : 0 ≤ √(π/2))

theorem Small.enclose (h : Small a b A₀ B₀ n k)
    (hD : 0 < D) (hd : 0 < d) (ha : a=(ℓ-L)/D) (hb : b=(d/D)^2-1)
    {t p v err : ℝ}
    (ht : |P a b n| ≤ t) (hp : |P a b (n-1)| ≤ p)
    (hv : |(∑ i ∈ Finset.range (n+1), P a b i * center D ℓ (i+k))-v| ≤ err) :
    |heat d L k - v/D^(k+1)| ≤ (err+tailCost A₀ B₀ t p n k)/D^(k+1) := by
  have hs := (h.integrate hD hd ha hb).trans (h.upper ht hp)
  rw [←mul_div_cancel_left₀ (heat d L k) (pow_ne_zero (k+1) hD.ne'),←sub_div,
    abs_div,abs_of_pos (pow_pos hD _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub_le _ _ _).trans ((add_le_add hs hv).trans_eq (add_comm _ _))

#print axioms Small.enclose
#print axioms center_bound
#print axioms sec_step
#print axioms V_zero
#print axioms flank_step
#print axioms mu_zero
#print axioms mu_one
#print axioms mu_step
end AppendixE.Series.Thermal
