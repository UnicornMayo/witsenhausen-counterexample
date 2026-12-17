import Tilt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The damped binary density

A Boolean selects the full (false) or masked (true) Gaussian. The constant
Gaussian normalization is factored out. The midpoint coordinate y is signed.
-/

namespace Tilt
open Real Finset
noncomputable section

def extra (a : Bool) (u : ℝ) : ℝ := if a then exp (5 - u^2) else 0

def rho (a : Bool) (u : ℝ) : ℝ := (1 + extra a u)⁻¹

def ell (a : Bool) (u : ℝ) : ℝ := -(u^2)/2 - log (1 + extra a u)

def score (a : Bool) (u : ℝ) : ℝ := u * (1 - 2 * rho a u)

def curve (a : Bool) (u : ℝ) : ℝ :=
  1 - 2 * rho a u - 4 * u^2 * rho a u * (1 - rho a u)

theorem extra_nonneg (a : Bool) (u : ℝ) : 0 ≤ extra a u := by
  cases a <;> simp [extra, (exp_pos _).le]

theorem rho_bounds (a : Bool) (u : ℝ) : 0 ≤ rho a u ∧ rho a u ≤ 1 := by
  have h := extra_nonneg a u
  unfold rho
  rw [← one_div]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem dextra (a : Bool) (u : ℝ) :
    HasDerivAt (extra a) (-2 * u * extra a u) u := by
  cases a
  · simpa [extra] using! (hasDerivAt_const u (0 : ℝ))
  · have h := ((hasDerivAt_const u (5 : ℝ)).fun_sub ((hasDerivAt_id' u).fun_pow 2)).exp
    change HasDerivAt (fun t => exp (5-t^2)) (-2 * u * exp (5-u^2)) u
    convert h using 1
    norm_num
    ring

theorem dell (a : Bool) (u : ℝ) : HasDerivAt (ell a) (score a u) u := by
  have hn : 1 + extra a u ≠ 0 := by linarith [extra_nonneg a u]
  have h := ((((hasDerivAt_id' u).fun_pow 2).neg).div_const (2 : ℝ)).fun_sub
    (((hasDerivAt_const u (1 : ℝ)).fun_add (dextra a u)).log hn)
  convert h using 1 <;> try rfl
  unfold score rho
  norm_num
  field_simp
  ring

theorem drho (a : Bool) (u : ℝ) :
    HasDerivAt (rho a) (2 * u * rho a u * (1 - rho a u)) u := by
  have hn : 1 + extra a u ≠ 0 := by linarith [extra_nonneg a u]
  have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (dextra a u)).inv hn
  convert h using 1 <;> try rfl
  unfold rho
  field_simp
  ring

theorem dscore (a : Bool) (u : ℝ) : HasDerivAt (score a) (curve a u) u := by
  have h := (hasDerivAt_id' u).fun_mul <|
    (hasDerivAt_const u (1 : ℝ)).fun_sub ((drho a u).const_mul 2)
  convert h using 1 <;> try rfl
  unfold curve
  ring

theorem curve_le (a : Bool) (u : ℝ) : curve a u ≤ 1 := by
  obtain ⟨h, h'⟩ := rho_bounds a u
  have hg := sub_nonneg.mpr h'
  unfold curve
  exact sub_le_self _ (by positivity) |>.trans (sub_le_self _ (by positivity))

theorem curve_outer (a : Bool) {u : ℝ} (hu : 4 ≤ u^2) : curve a u ≤ 0 := by
  have he : extra a u ≤ 3 := by
    cases a
    · norm_num [extra]
    · exact (exp_le_exp.mpr (by linarith : 5 - u^2 ≤ 1)).trans exp_one_lt_three.le
  have h : 1/4 ≤ rho a u := by
    have hn := extra_nonneg a u
    unfold rho
    rw [← one_div (1 + _)]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨h₀, h₁⟩ := rho_bounds a u
  have hl : 1 ≤ 4 * u^2 * rho a u := by
    linarith only [mul_le_mul_of_nonneg_right hu h₀, h]
  unfold curve
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h₁), h₀]

private theorem mask_tangent {v : ℝ} (hv : 71/50 ≤ v) :
    (v - 71/50) * exp (5 - v^2) ≤ v + 71/50 := by
  have he : exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have h : 8 * (v - 71/50) ≤ (v + 71/50) * exp (v^2 - 3) := by
    have ha : 0 ≤ v + 71/50 := by linarith
    have hb : 8 * (v - 71/50) ≤ (v + 71/50) * (v^2 - 3 + 1) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (v-71/50)),
        sq_nonneg (v-71/50), hv]
    exact hb.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha)
  apply le_of_mul_le_mul_right _ (exp_pos (v^2 - 3))
  rw [mul_assoc, ← exp_add, show 5 - v^2 + (v^2 - 3) = (2:ℝ) by ring]
  linarith only [h, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hv)]

/-- A rational bound suffices in the central region. -/
theorem central_score {u : ℝ} (hu : u^2 ≤ 5) : |score true u| ≤ 71/50 := by
  have he : 1 ≤ exp (5-u^2) := one_le_exp_iff.mpr (by linarith)
  have hn : 0 < 1 + exp (5-u^2) := by positivity
  have h : 0 ≤ 1 - 2 * rho true u := by
    change 0 ≤ 1 - 2 * (1 + exp (5-u^2))⁻¹
    rw [← div_eq_mul_inv]
    exact sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by linarith))
  unfold score
  rw [abs_mul, abs_of_nonneg h]
  by_cases ha : |u| ≤ 71/50
  · have h' := (rho_bounds true u).1
    linarith only [ha, mul_nonneg (abs_nonneg u) h']
  · have hm := mask_tangent (le_of_not_ge ha)
    rw [sq_abs] at hm
    change |u| * (1 - 2 * (1 + exp (5-u^2))⁻¹) ≤ 71/50
    field_simp
    linarith only [hm]

def g (a : Bool) (y d : ℝ) : ℝ := 2 * log d + ell a (d/2 + y)
def b (a : Bool) (y d : ℝ) : ℝ := 2/d + score a (d/2 + y) / 2
def k (a : Bool) (y d : ℝ) : ℝ := -2/d^2 + curve a (d/2 + y) / 4
def slopeBase (d : ℝ) : ℝ := max (1 + 2/d) (d/4 - 2/d)
def gamma (a : Bool) (y d : ℝ) : ℝ := if a = true ∧ (d/2+y)^2 ≤ 5 then 1 else 0

theorem dg (a : Bool) (y : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (g a y) (b a y d) d := by
  have h := (((hasDerivAt_id' d).log hd.ne').const_mul 2).fun_add
    ((dell a _).comp d (((hasDerivAt_id' d).div_const 2).add_const y))
  convert h using 1 <;> try rfl
  unfold b
  ring

theorem db (a : Bool) (y : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (b a y) (k a y d) d := by
  have h := ((hasDerivAt_const d (2 : ℝ)).div (hasDerivAt_id' d) hd.ne').fun_add
    (((dscore a _).comp d (((hasDerivAt_id' d).div_const 2).add_const y)).div_const 2)
  convert h using 1 <;> try rfl
  unfold k
  ring

theorem exp_g (a : Bool) (y : ℝ) {d : ℝ} (hd : 0 < d) :
    exp (g a y d) = d^2 * exp (-((d/2+y)^2)/2) / (1 + extra a (d/2+y)) := by
  have h : 0 < 1 + extra a (d/2+y) := by linarith [extra_nonneg a (d/2+y)]
  unfold g ell
  rw [exp_add, exp_sub, two_mul, exp_add, exp_log hd, exp_log h, sq d, mul_div_assoc]

theorem curvature (a : Bool) (y d : ℝ) {z : ℝ} (hz : |z| ≤ 1/20) :
    k a y (d+z) ≤ gamma a y d / 4 := by
  have h : curve a ((d+z)/2+y) ≤ gamma a y d := by
    unfold gamma
    split
    · exact curve_le _ _
    · rename_i h
      cases a
      · norm_num [curve, rho, extra]
      · have hu : 5 < (d/2+y)^2 := lt_of_not_ge fun hu => h ⟨rfl, hu⟩
        have hz' : z^2 ≤ (1/20:ℝ)^2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hz 2
        apply curve_outer
        linarith only [hu, hz', sq_nonneg ((d/2+y)/2 + 4*z)]
  unfold k
  have h' : -2 / (d+z)^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  linarith only [h, h']

private theorem slope_outer {a : Bool} {y d : ℝ} (hd : 0 < d)
    (hh : ¬(a = true ∧ (d/2+y)^2 ≤ 5)) :
    |b a y d| ≤ slopeBase d + |y|/2 := by
  have h : 1/2 ≤ rho a (d/2+y) := by
    cases a
    · norm_num [rho, extra]
    · have hu : 5 < (d/2+y)^2 := lt_of_not_ge fun hu => hh ⟨rfl, hu⟩
      have he : exp (5-(d/2+y)^2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      change 1/2 ≤ (1 + exp (5-(d/2+y)^2))⁻¹
      rw [← one_div (1 + _)]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let t := 2 * rho a (d/2+y) - 1
  have h0 : 0 ≤ t := by unfold t; linarith
  have h1 : t ≤ 1 := by unfold t; linarith [(rho_bounds a (d/2+y)).2]
  have hr : -|y| ≤ t * y ∧ t * y ≤ |y| := abs_le.mp (by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg y) h1)
  have hb : b a y d = 2/d - t*d/4 - t*y/2 := by
    unfold b score t
    ring
  rw [hb]
  unfold slopeBase
  apply abs_le.mpr
  constructor
  · linarith only [hr.2, mul_le_mul_of_nonneg_right h1 hd.le, le_max_right (1+2/d) (d/4-2/d)]
  · linarith only [hr.1, mul_nonneg h0 hd.le, le_max_left (1+2/d) (d/4-2/d)]

theorem slope_budget (a : Bool) (y : ℝ) {d : ℝ} (hd : 0 < d) :
    (b a y d)^2 + 2 * |b a y d| + gamma a y d ≤
      (slopeBase d + |y|/2)^2 + 2 * (slopeBase d + |y|/2) := by
  rw [← sq_abs (b a y d)]
  unfold gamma
  split
  · rename_i h
    obtain ⟨rfl, hu⟩ := h
    have hb : |b true y d| ≤ 2/d + 71/100 := by
      unfold b
      apply (abs_add_le _ _).trans
      rw [abs_of_pos (show 0 < 2/d by positivity), abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      linarith only [central_score hu]
    have hl : |b true y d| + 29/100 ≤ slopeBase d + |y|/2 := by
      unfold slopeBase
      linarith only [hb, le_max_left (1+2/d) (d/4-2/d), abs_nonneg y]
    have hlt : 1 ≤ slopeBase d + |y|/2 := by
      unfold slopeBase
      linarith only [le_max_left (1+2/d) (d/4-2/d), abs_nonneg y, (show 0 < 2/d by positivity)]
    have hsq := pow_le_pow_left₀ (abs_nonneg (b true y d))
      (show |b true y d| ≤ slopeBase d + |y|/2 - 29/100 by linarith only [hl]) 2
    linarith only [hsq, hl, hlt]
  · rename_i h
    have hb := slope_outer hd h
    linarith only [hb, pow_le_pow_left₀ (abs_nonneg _) hb 2]

/-- The exact draw-dependent correction in the new paths.tex. -/
def damp (r y : ℝ) := (11 * (1+r)^2 - 10) / 32000 + (11/12800) * y^2

theorem damp_budget (a : Bool) (y : ℝ) {d r : ℝ} (hd : 0 < d)
    (hr : slopeBase d ≤ r) :
    (1/20:ℝ)^2 * ((b a y d)^2 + 2 * |b a y d| + gamma a y d) / 8 ≤ damp r y := by
  have h0 : 0 ≤ 1 + slopeBase d := by
    unfold slopeBase
    linarith only [le_max_left (1+2/d) (d/4-2/d), (show 0 < 2/d by positivity)]
  have hb : (1 + slopeBase d)^2 ≤ (1 + r)^2 :=
    pow_le_pow_left₀ h0 (by linarith) 2
  unfold damp
  linarith only [hb, slope_budget a y hd, sq_abs y, sq_nonneg (1 + slopeBase d - 5*|y|)]

theorem log_taylor (a : Bool) (y : ℝ) {d z : ℝ} (hd : 1/20 < d)
    (hz : |z| ≤ 1/20) :
    g a y (d+z) ≤ g a y d + b a y d * z + gamma a y d * (1/20)^2/8 := by
  have ht (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) 1) : |t*z| ≤ 1/20 := by
    rw [abs_mul, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans hz
  have hp (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) 1) : 0 < d+t*z := by
    linarith only [hd, (abs_le.mp (ht t h)).1]
  have hd' (t : ℝ) : HasDerivAt (fun u => d + u*z) z t := by
    simpa using! (((hasDerivAt_id' t).mul_const z).const_add d)
  have hγ : 0 ≤ gamma a y d / 4 := by unfold gamma; split <;> norm_num
  have hb : z^2 ≤ (1/20:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have h := taylor (f := fun t => g a y (d+t*z))
    (g := fun t => b a y (d+t*z) * z) (k := fun t => k a y (d+t*z) * z * z)
    (C := gamma a y d / 4 * (1/20)^2)
    (fun t hs => (dg a y (hp t hs)).comp (h := fun u => d + u * z) t (hd' t))
    (fun t hs => ((db a y (hp t hs)).comp (h := fun u => d + u * z) t (hd' t)).mul_const z)
    (fun t hs => by
      rw [mul_assoc, ← sq]
      exact mul_le_mul (curvature a y d (ht t hs)) hb (sq_nonneg _) hγ)
  simp only [one_mul, zero_mul, add_zero] at h
  linarith only [h]

theorem damp_point (a : Bool) (y : ℝ) {d z r : ℝ} (hd : 1/20 < d)
    (hz : |z| ≤ 1/20) (hr : slopeBase d ≤ r) :
    exp (g a y (d+z) - damp r y) ≤
      exp (g a y d) * exp (b a y d * z) /
        exp ((1/20:ℝ)^2 * ((b a y d)^2 + 2*|b a y d|) / 8) := by
  rw [← exp_add, ← exp_sub, exp_le_exp]
  linarith only [log_taylor a y hd hz, damp_budget a y (by linarith : 0 < d) hr]

end
end Tilt

