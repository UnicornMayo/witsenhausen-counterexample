import FSpreadSeries
/-! From a finite polynomial bound to an infinite tail. Fatou gives both
the square integrability and the same bound for the limiting function. -/

noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixE.Series
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000


theorem fatou {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (h : ∀ n, Integrable (F n) volume ∧ (∫ x, F n x) ≤ B)
    (hm : ∀ n, Measurable (F n))
    (hp : ∀ n x, 0 ≤ F n x)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Integrable g volume ∧ (∫ x, g x) ≤ B := by
  have hg : 0 ≤ᵐ[volume] g :=
    ae_of_all _ fun x => ge_of_tendsto (ht x) (Eventually.of_forall fun n => hp n x)
  have hB := le_trans (integral_nonneg (hp 0)) (h 0).2
  have he : (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal B := by
    have hl := lintegral_liminf_le (μ:=volume) (u:=atTop)
      (f:=fun n x => ENNReal.ofReal (F n x)) (fun n => (hm n).ennreal_ofReal)
    have eq (x : ℝ) : liminf (fun n => ENNReal.ofReal (F n x)) atTop =
        ENNReal.ofReal (g x) := (ENNReal.tendsto_ofReal (ht x)).liminf_eq
    simp_rw [eq] at hl
    refine hl.trans (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_)))
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (h n).1 (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (h n).2
  have hi : Integrable g volume :=
    ⟨(measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hg).mpr (lt_of_le_of_lt he ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hg, ENNReal.ofReal_le_ofReal_iff hB] at he
  exact ⟨hi,he⟩

theorem poly_square (P : Polynomial ℝ) :
    Integrable (fun x => phi x * P.eval x ^ 2) volume ∧
    Integrable (fun x => phi x * deriv (fun t => P.eval t) x ^ 2) volume := by
  constructor
  · simpa only [sq,Polynomial.eval_mul] using (poly_good (P * P)).1
  · simp_rw [(P.hasDerivAt _).deriv]
    simpa only [sq,Polynomial.eval_mul] using (poly_good (Polynomial.derivative P * Polynomial.derivative P)).1

variable {W : Measure ℝ} [IsProbabilityMeasure W] {b : ℝ}

theorem local_tail (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) (n : ℕ) :
    Integrable (fun x => phi x * (remain W n x)^2) volume ∧
    Integrable (fun x => phi x * deriv (remain W n) x ^ 2) volume ∧
    (∫ x, phi x * (remain W n x)^2) ≤ moment W 2 ^ 2 * tail b 1 n ∧
    (∫ x, phi x * deriv (remain W n) x ^ 2) ≤ moment W 2 ^ 2 * tail b 1 n := by
  have hp : Measurable phi := (show Continuous phi from
    continuous_iff_continuousAt.mpr fun x => (Free.dphi x).continuousAt).measurable
  let P := segment W n
  let F := fun k x => phi x * (P k).eval x ^ 2
  let G := fun k x => phi x * deriv (fun t => (P k).eval t) x ^ 2
  have hF (k : ℕ) (x : ℝ) : 0 ≤ F k x := mul_nonneg (phi_pos _).le (sq_nonneg _)
  have hG (k : ℕ) (x : ℝ) : 0 ≤ G k x := mul_nonneg (phi_pos _).le (sq_nonneg _)
  have h (k : ℕ) : (∫ x, G k x) + (∫ x, F k x) ≤ moment W 2 ^ 2 * tail b 1 n := by
    simpa only [one_mul] using segment_bound hb zero_le_one n k
  have h₁ := fatou (F:=F) (g:=fun x => phi x * (remain W n x)^2)
    (fun k => ⟨(poly_square (P k)).1,
      (le_add_of_nonneg_left (integral_nonneg (hG k))).trans (h k)⟩)
    (fun k => hp.mul (((P k).continuous.measurable).pow_const _)) hF
    (fun x => ((segment_tendsto hb hc n x).pow 2).const_mul _)
  have h₂ := fatou (F:=G) (g:=fun x => phi x * deriv (remain W n) x ^ 2)
    (fun k => ⟨(poly_square (P k)).2,
      (le_add_of_nonneg_right (integral_nonneg (hF k))).trans (h k)⟩)
    (fun k => hp.mul ((measurable_deriv _).pow_const _)) hG
    (fun x => ((dsegment_tendsto hb hc n x).pow 2).const_mul _)
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

theorem L2_convergence (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) :
    Tendsto (fun n => ∫ x, phi x * (remain W n x)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, phi x * deriv (remain W n) x ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n => moment W 2 ^ 2 * tail b 1 n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_zero b 1).const_mul (moment W 2 ^ 2)
  exact ⟨squeeze_zero (fun _ => integral_nonneg fun x =>
      mul_nonneg (phi_pos x).le (sq_nonneg _)) (fun n => (local_tail hb hc n).2.2.1) h,
    squeeze_zero (fun _ => integral_nonneg fun x =>
      mul_nonneg (phi_pos x).le (sq_nonneg _)) (fun n => (local_tail hb hc n).2.2.2) h⟩

#print axioms fatou
#print axioms local_tail
#print axioms L2_convergence
end AppendixF.Spread
