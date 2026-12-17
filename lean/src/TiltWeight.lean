import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds

namespace Tilt
open Real Finset MeasureTheory intervalIntegral
noncomputable section

/- The source variable is in units of its standard deviation. The scale
factor S/√(2π) is outside the integral. -/
def core (x : ℝ) : ℝ := exp (-(x^2)/2)

def mass (z r : ℝ) := ∫ t in z-r..z+r, core t

def scale : ℝ := 2000000000 / √(2*π)

def weight (z r : ℝ) : ℤ := ⌊scale * mass z r⌋

theorem core_cont : Continuous core := by unfold core; fun_prop

theorem mass_anti {x y r : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hr : 0 ≤ r) :
    mass y r ≤ mass x r := by
  have h : (∫ t in x..y, core (t+r)) ≤ ∫ t in x..y, core (t-r) := by
    apply integral_mono_on hy
      ((show Continuous (fun t => core (t+r)) by exact core_cont.comp (by fun_prop)).intervalIntegrable _ _)
      ((show Continuous (fun t => core (t-r)) by exact core_cont.comp (by fun_prop)).intervalIntegrable _ _)
    intro t ht
    exact exp_le_exp.mpr (by linarith only [mul_nonneg (hx.trans ht.1) hr])
  rw [integral_comp_add_right, integral_comp_sub_right] at h
  have h₁ := integral_add_adjacent_intervals
    (core_cont.intervalIntegrable (μ := volume) (x-r) (x+r))
    (core_cont.intervalIntegrable (x+r) (y+r))
  have h₂ := integral_add_adjacent_intervals
    (core_cont.intervalIntegrable (μ := volume) (x-r) (y-r))
    (core_cont.intervalIntegrable (y-r) (y+r))
  unfold mass
  linarith only [h, h₁, h₂]

theorem mass_pair (z r : ℝ) :
    mass z r = ∫ t in (0:ℝ)..r, core (z-t) + core (z+t) := by
  rw [intervalIntegral.integral_add
    ((show Continuous (fun t => core (z-t)) by exact core_cont.comp (by fun_prop)).intervalIntegrable _ _)
    ((show Continuous (fun t => core (z+t)) by exact core_cont.comp (by fun_prop)).intervalIntegrable _ _)]
  rw [integral_comp_sub_left, integral_comp_add_left, sub_zero, add_zero]
  exact (integral_add_adjacent_intervals
    (core_cont.intervalIntegrable _ _) (core_cont.intervalIntegrable _ _)).symm

theorem pair_eq (z t : ℝ) :
    core (z-t) + core (z+t) = 2 * exp (-(z^2 + t^2)/2) * cosh (z*t) := by
  unfold core
  rw [cosh_eq, show -((z-t)^2)/2 = -(z^2+t^2)/2 + z*t by ring,
    show -((z+t)^2)/2 = -(z^2+t^2)/2 + -(z*t) by ring,
    exp_add, exp_add]
  ring

theorem pair_cont (z : ℝ) : Continuous (fun t => core (z-t) + core (z+t)) :=
  (core_cont.comp (by fun_prop)).add (core_cont.comp (by fun_prop))

theorem mass_ratio {x y r : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hr : 0 ≤ r) :
    mass x r ≤ exp ((y^2-x^2)/2) * mass y r := by
  rw [mass_pair, mass_pair, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on hr ((pair_cont x).intervalIntegrable _ _)
    ((continuous_const.mul (pair_cont y)).intervalIntegrable _ _) ?_
  intro t ht
  rw [pair_eq, pair_eq, ← mul_assoc, mul_left_comm (exp _) 2, ← exp_add,
    show (y^2-x^2)/2 + -(y^2 + t^2)/2 = -(x^2 + t^2)/2 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hx ht.1),
    abs_of_nonneg (mul_nonneg (hx.trans hy) ht.1)]
  exact mul_le_mul_of_nonneg_right hy ht.1

theorem exp_small : exp (48/1000) ≤ (1049171:ℝ)/1000000 := by
  apply (exp_bound' (by norm_num : (0:ℝ) ≤ 48/1000) (by norm_num)
    (show 0 < 5 by decide)).trans
  norm_num [sum_range_succ, Nat.factorial]

theorem exp_large : exp (11523528/1000000) ≤ (102000:ℝ) := by
  have hh : exp (11523528/16000000) ≤ (2056:ℝ)/1000 := by
    apply (exp_bound' (by norm_num : (0:ℝ) ≤ 11523528/16000000) (by norm_num)
      (show 0 < 7 by decide)).trans
    norm_num [sum_range_succ, Nat.factorial]
  have h := pow_le_pow_left₀ (exp_pos _).le hh 16
  rw [← exp_nat_mul] at h
  rw [show (11523528:ℝ)/1000000 = (↑(16:ℕ):ℝ) * (11523528/16000000) by norm_num]
  exact h.trans (by norm_num)

theorem scale_lower : 780000000 ≤ scale := by
  have h : √(2*π) ≤ 100/39 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
  unfold scale
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h]

theorem mass_abs (z r : ℝ) : mass |z| r = mass z r := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, mass_pair, mass_pair]
  simp only [pair_eq, neg_sq, neg_mul, cosh_neg]

theorem mass_radius {z a r : ℝ} (ha : 0 ≤ a) (hr : a ≤ r) :
    mass z a ≤ mass z r := by
  apply integral_mono_interval (by linarith) (by linarith) (by linarith)
    _ (core_cont.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun t => (exp_pos _).le

/-- Coarse lower bound by integrating the even pair on a fixed subinterval.
This avoids any numerical endpoint oracle. -/
theorem mass_lower {z r : ℝ} (hz : |z| ≤ 24/5) (hr : 84/1000 ≤ r) :
    (84/1000) * (2/102000) ≤ mass z r := by
  rw [← mass_abs z]
  refine le_trans ?_ (mass_radius (by norm_num : (0:ℝ) ≤ 84/1000) hr)
  rw [mass_pair]
  have h : (∫ _ : ℝ in (0:ℝ)..(84/1000), (2:ℝ)/102000) = (84/1000) * (2/102000) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← h]
  refine integral_mono_on (by norm_num)
    (continuous_const.intervalIntegrable _ _) ((pair_cont _).intervalIntegrable _ _) ?_
  intro t ht
  rw [pair_eq]
  have hh : (|z|^2+t^2)/2 ≤ 11523528/1000000 := by
    linarith only [pow_le_pow_left₀ (abs_nonneg z) hz 2, pow_le_pow_left₀ ht.1 ht.2 2]
  have he : 1/102000 ≤ exp (-(|z|^2+t^2)/2) := by
    rw [neg_div, exp_neg, ← one_div (exp _)]
    exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hh).trans exp_large)
  exact (show 2/102000 ≤ 2*exp (-(|z|^2+t^2)/2) by linarith).trans
    (le_mul_of_one_le_right (by positivity) (one_le_cosh _))

theorem weight_lower {z r : ℝ} (hz : |z| ≤ 24/5) (hr : 84/1000 ≤ r) :
    1280 ≤ weight z r := by
  unfold weight
  rw [Int.le_floor]
  have h := mul_le_mul scale_lower (mass_lower hz hr) (by norm_num)
    (by linarith [scale_lower] : 0 ≤ scale)
  norm_num at *
  linarith

/-- Ratio across a location step, *including* the final integer floor. -/
theorem weight_adjacent {x y r : ℝ} (hx : |x| ≤ 24/5) (hy : |y| ≤ 24/5)
    (hxy : |x-y| ≤ 1/100) (hr : 84/1000 ≤ r) :
    (weight x r : ℝ) ≤ (weight y r : ℝ) * (1+1/20) := by
  have hs : 0 ≤ scale := by linarith [scale_lower]
  have hp : 0 ≤ mass y r := le_trans (by norm_num) (mass_lower hy hr)
  have h : scale * mass x r ≤ (1049171/1000000) * (scale * mass y r) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hs
    rcases le_total |x| |y| with h|h
    · have hw : |y|-|x| ≤ 1/100 := by
        rw [← abs_sub_comm] at hxy
        exact (abs_sub_abs_le_abs_sub y x).trans hxy
      have hb : (|y|^2-|x|^2)/2 ≤ 48/1000 := by
        have he := mul_le_mul hw (add_le_add hy hx) (by positivity) (by norm_num)
        linarith only [he]
      have he := (exp_le_exp.mpr hb).trans exp_small
      have hu := mass_ratio (abs_nonneg _) h (by linarith : 0 ≤ r)
      rw [mass_abs, mass_abs] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right he hp)
    · have hu := mass_anti (abs_nonneg _) h (by linarith : 0 ≤ r)
      rw [mass_abs, mass_abs] at hu
      exact hu.trans (le_mul_of_one_le_left hp (by norm_num))
  have h₁ : (weight x r : ℝ) ≤ scale * mass x r := Int.floor_le _
  have h₂ : scale * mass y r < (weight y r : ℝ) + 1 := Int.lt_floor_add_one _
  have hl : (1280 : ℝ) ≤ weight y r := by exact_mod_cast weight_lower hy hr
  linarith only [h₁, h₂, hl, h]

/-- Radius and location in units of one source standard deviation.
The argument m is an integer mark in units 1/200. -/
def vertexRadius (a : Bool) (m : ℤ) : ℝ :=
  ((if a then 706 else 560) - 7 * (m : ℝ)) / 1000

def vertexWeight (a : Bool) (m i : ℤ) : ℤ :=
  weight ((i : ℝ)/100) (vertexRadius a m)

theorem radius_lower (a : Bool) {m : ℤ} (hm : m ≤ 68) : 84/1000 ≤ vertexRadius a m := by
  have h : (m:ℝ) ≤ 68 := by exact_mod_cast hm
  cases a <;> norm_num [vertexRadius] <;> linarith

theorem location_bound {i : ℤ} (hi : |i| ≤ 480) : |(i:ℝ)/100| ≤ 24/5 := by
  have h : |(i:ℝ)| ≤ 480 := by exact_mod_cast hi
  rw [abs_div]
  norm_num
  linarith

theorem vertex_lower (a : Bool) {m i : ℤ} (hm : m ≤ 68) (hi : |i| ≤ 480) :
    1280 ≤ vertexWeight a m i :=
  weight_lower (location_bound hi) (radius_lower a hm)

theorem vertex_adjacent (a : Bool) {m i j : ℤ} (hm : m ≤ 68)
    (hi : |i| ≤ 480) (hj : |j| ≤ 480) (hij : |i-j| ≤ 1) :
    (vertexWeight a m i : ℝ) ≤ (vertexWeight a m j : ℝ) * (1+1/20) := by
  apply weight_adjacent (location_bound hi) (location_bound hj) _ (radius_lower a hm)
  have h : |(i:ℝ)-(j:ℝ)| ≤ 1 := by exact_mod_cast hij
  rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 100 by norm_num)]
  linarith

end
end Tilt

