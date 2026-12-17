import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Weighted rounding and transfer of binary credit in Appendix C

All finite expectations are written as weighted sums. The tilt estimate uses
unnormalized weights, so it can be applied before summing over marks.
-/

namespace Tilt
open Finset Real
noncomputable section

/-- Taylor's upper bound on the unit interval. -/
theorem taylor {f g k : ℝ → ℝ} {C : ℝ}
    (df : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (k t) t)
    (hk : ∀ t ∈ Set.Icc (0 : ℝ) 1, k t ≤ C) :
    f 1 ≤ f 0 + g 0 + C / 2 := by
  have bound {u v : ℝ → ℝ}
      (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
      (hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ≤ 0) :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≤ u 0 := by
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (𝕜 := ℝ) 0 1)
      (f := u) (f' := v) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hv x (interior_subset hx))
    exact fun t ht => hanti ⟨le_rfl, zero_le_one⟩ ht ht.1
  have first := bound (u := fun t => g t - C * t) (v := fun t => k t - C)
    (fun t ht => by simpa using! (dg t ht).sub ((hasDerivAt_id' t).const_mul C))
    (fun t ht => sub_nonpos.mpr (hk t ht))
  have second := bound (u := fun t => f t - g 0 * t - C / 2 * t ^ 2)
    (v := fun t => g t - g 0 - C / 2 * (2 * t))
    (fun t ht => by
      simpa using! ((df t ht).sub ((hasDerivAt_id' t).const_mul (g 0))).sub
        (((hasDerivAt_id' t).pow 2).const_mul (C/2)))
    (fun t ht => by linarith only [first t ht])
    1 ⟨zero_le_one, le_rfl⟩
  linarith only [second]

variable {ι : Type*} {s : Finset ι} {p z : ι → ℝ}

private theorem variance {m V : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hpos : 0 < ∑ i ∈ s, p i) (hz : ∀ i ∈ s, (z i - m)^2 ≤ V) :
    (((∑ i ∈ s, p i * z i * z i) * (∑ i ∈ s, p i) -
     (∑ i ∈ s, p i * z i) * (∑ i ∈ s, p i * z i)) / (∑ i ∈ s, p i)^2) ≤ V := by
  have h : (∑ i ∈ s, p i * z i * z i) - 2 * m * (∑ i ∈ s, p i * z i) +
      m^2 * (∑ i ∈ s, p i) ≤ V * (∑ i ∈ s, p i) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i hi => by
      linarith only [mul_le_mul_of_nonneg_left (hz i hi) (hp i hi)]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    sq_nonneg ((∑ i ∈ s, p i * z i) - m * (∑ i ∈ s, p i))]

private theorem dsum (s : Finset ι) (p z : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i ∈ s, p i * exp (u * z i))
      (∑ i ∈ s, p i * exp (t * z i) * z i) t := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [one_mul, mul_assoc] using (((hasDerivAt_id' t).mul_const (z i)).exp.const_mul (p i))

/-- Finite Hoeffding bound, allowing unnormalized strictly positive total mass.
The interval is encoded by a common center and squared radius. -/
theorem hoeffding {m V : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hpos : 0 < ∑ i ∈ s, p i) (hz : ∀ i ∈ s, (z i - m)^2 ≤ V) :
    (∑ i ∈ s, p i * exp (z i)) ≤ (∑ i ∈ s, p i) *
      exp ((∑ i ∈ s, p i * z i) / (∑ i ∈ s, p i) + V/2) := by
  let A := fun t => ∑ i ∈ s, p i * exp (t * z i)
  let B := fun t => ∑ i ∈ s, p i * exp (t * z i) * z i
  let C := fun t => ∑ i ∈ s, p i * exp (t * z i) * z i * z i
  have ha (t : ℝ) : 0 < A t := by
    have he : ∃ i ∈ s, 0 < p i := by
      by_contra! hn
      exact (not_le.mpr hpos) (sum_nonpos hn)
    obtain ⟨i, hi, hpi⟩ := he
    exact sum_pos' (fun j hj => mul_nonneg (hp j hj) (exp_pos _).le)
      ⟨i, hi, mul_pos hpi (exp_pos _)⟩
  have da (t : ℝ) : HasDerivAt A (B t) t := dsum s p z t
  have db (t : ℝ) : HasDerivAt B (C t) t := by
    unfold B C
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [one_mul, mul_assoc] using
      ((((hasDerivAt_id' t).mul_const (z i)).exp.const_mul (p i)).mul_const (z i))
  have h := taylor (f := fun t => log (A t)) (g := fun t => B t / A t)
    (k := fun t => (C t * A t - B t * B t) / (A t)^2) (C := V)
    (fun t _ => (da t).log (ha t).ne')
    (fun t _ => (db t).div (da t) (ha t).ne')
    (fun t _ => variance (p := fun i => p i * exp (t * z i))
      (fun i hi => mul_nonneg (hp i hi) (exp_pos _).le) (ha t) hz)
  have hh := exp_le_exp.mpr h
  rw [exp_log (ha 1), add_assoc, exp_add, exp_log (ha 0)] at hh
  simpa only [A, B, zero_mul, exp_zero, mul_one, one_mul] using hh

/-- The zero-mean condition bounds the mean absolute displacement by half
the interval width, for arbitrary placement of the interval. -/
theorem meanAbs {η m : ℝ} (hη : 0 < η) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hz : ∀ i ∈ s, (z i - m)^2 ≤ η^2/4) (h0 : (∑ i ∈ s, p i * z i) = 0) :
    (∑ i ∈ s, p i * |z i|) ≤ η/2 * (∑ i ∈ s, p i) := by
  apply le_of_mul_le_mul_left _ hη
  calc
    _ ≤ η * (η/2 * (∑ i ∈ s, p i)) + 2*m * (∑ i ∈ s, p i * z i) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have h : η * |z i| ≤ η^2/2 + 2*m * z i := by
        linarith only [hz i hi, sq_nonneg m, sq_nonneg (|z i| - η/2), sq_abs (z i)]
      linarith only [mul_le_mul_of_nonneg_left h (hp i hi)]
    _ = _ := by rw [h0, mul_zero, add_zero]

variable {w : ι → ℝ}

/-- Covariance estimate. The prices lie in an interval of length Δ.
This applies both to weight bias and to the mark deduction. -/
theorem covariance {η m l Δ : ℝ} (hη : 0 < η) (hΔ : 0 ≤ Δ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hz : ∀ i ∈ s, (z i - m)^2 ≤ η^2/4) (h0 : (∑ i ∈ s, p i * z i) = 0)
    (hw : ∀ i ∈ s, l ≤ w i ∧ w i ≤ l + Δ) :
    |∑ i ∈ s, p i * w i * z i| ≤ (∑ i ∈ s, p i) * (Δ * η / 4) := by
  let c := l + Δ/2
  have hc : (∑ i ∈ s, p i * w i * z i) = ∑ i ∈ s, (w i - c) * (p i * z i) := by
    calc
      _ = (∑ i ∈ s, p i * w i * z i) - c * (∑ i ∈ s, p i * z i) := by rw [h0, mul_zero, sub_zero]
      _ = _ := by rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [hc]
  calc
    _ ≤ ∑ i ∈ s, |(w i - c) * (p i * z i)| := abs_sum_le_sum_abs _ _
    _ ≤ Δ/2 * ∑ i ∈ s, p i * |z i| := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hp i hi)]
      have hwb : |w i - c| ≤ Δ/2 := by
        obtain ⟨h, h'⟩ := hw i hi
        unfold c
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right hwb (mul_nonneg (hp i hi) (abs_nonneg _))
    _ ≤ Δ/2 * (η/2 * ∑ i ∈ s, p i) :=
      mul_le_mul_of_nonneg_left (meanAbs hη hp hz h0) (by positivity)
    _ = _ := by ring

/-- Weighted exponential moment bound, allowing general dependence
provided the bias inequality is known. -/
theorem tiltOfBias {η m : ℝ} (b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpos : 0 < ∑ i ∈ s, p i)
    (hz : ∀ i ∈ s, (z i - m)^2 ≤ η^2/4)
    (hbias : |∑ i ∈ s, p i * z i| ≤ (∑ i ∈ s, p i) * (η^2/4)) :
    (∑ i ∈ s, p i * exp (b * z i)) ≤ (∑ i ∈ s, p i) * exp (η^2 * (b^2 + 2 * |b|) / 8) := by
  have h : ∀ i ∈ s, (b * z i - b * m)^2 ≤ b^2 * (η^2/4) := fun i hi => by
    rw [← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_left (hz i hi) (sq_nonneg _)
  refine (hoeffding hp hpos (z := fun i => b * z i) h).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hpos.le
  rw [← le_sub_iff_add_le, div_le_iff₀ hpos]
  have hsum : (∑ i ∈ s, p i * (b * z i)) = b * (∑ i ∈ s, p i * z i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  apply (le_abs_self _).trans
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hbias (abs_nonneg b)]

/-- Equation `tiltcredit` for one fixed mark. Normalization of the
location probabilities is unnecessary. The ratio test is expressed
by the enclosing interval [l, l(1+η)] for the endpoint weight. -/
theorem tiltcredit {η m l : ℝ} (b : ℝ) (hη : 0 < η) (hl : 0 < l)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpos : 0 < ∑ i ∈ s, p i)
    (hz : ∀ i ∈ s, (z i - m)^2 ≤ η^2/4) (h0 : (∑ i ∈ s, p i * z i) = 0)
    (hw : ∀ i ∈ s, l ≤ w i ∧ w i ≤ l * (1+η)) :
    (∑ i ∈ s, p i * w i * exp (b * z i)) ≤
      (∑ i ∈ s, p i * w i) * exp (η^2 * (b^2 + 2*|b|) / 8) := by
  have hlow : (∑ i ∈ s, p i) * l ≤ ∑ i ∈ s, p i * w i := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw i hi).1 (hp i hi)
  apply tiltOfBias (p := fun i => p i * w i) b
    (fun i hi => mul_nonneg (hp i hi) (hl.le.trans (hw i hi).1))
    ((mul_pos hpos hl).trans_le hlow) hz
  have hwb : ∀ i ∈ s, l ≤ w i ∧ w i ≤ l + l * η := fun i hi =>
    ⟨(hw i hi).1, by simpa only [mul_add, mul_one] using (hw i hi).2⟩
  refine (covariance hη (mul_pos hl hη).le hp hz h0 hwb).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg η)]

end
end Tilt

