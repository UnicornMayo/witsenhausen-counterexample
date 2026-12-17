import MBridgeBinaryBWeightPoint
import BBase

/-! The Gaussian weight-change estimate, including finiteness at zero,
and the equality case for a Gaussian factor. -/
noncomputable section
namespace AppendixB.Weight
open Real MeasureTheory
set_option maxHeartbeats 1600000

variable {ψ p q : ℝ → ℝ} {κ d L : ℝ}

/-- Only the shifted convolution needs an integrability hypothesis. -/
theorem change_with_integrable (hκ : 0 < κ) (hd : 0 < d)
    (hp : ∀ x, 0 < ψ x) (he : ∀ x, ψ (-x) = ψ x)
    (h1 : ∀ x, HasDerivAt (fun u => log (ψ u)) (p x) x)
    (h2 : ∀ x, HasDerivAt p (q x) x) (hl : ∀ x, -κ ≤ q x)
    (hi : Integrable (integrand ψ d L) volume) :
    Integrable (integrand ψ d 0) volume ∧
      exp (-L^2/(2*(d^2+1/κ))) * Z ψ d 0 ≤ Z ψ d L := by
  let s := shift κ d L
  let c := exp (-L^2/(2*(d^2+1/κ)))
  have hc : 0 < c := exp_pos _
  have hv := log_convex h1 h2 hl
  have bound (x : ℝ) : c * integrand ψ d 0 x ≤
      1/2*integrand ψ d L (x+s) + 1/2*integrand ψ d L (-x+s) := by
    unfold c
    rw [← shift_cost hκ hd]
    exact shifted_pair hp he hv d L s x
  have hψ : Continuous ψ := by
    have hll : Continuous (fun x => log (ψ x)) :=
      continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
    exact hll.rexp.congr (fun x => exp_log (hp x))
  have ht := hi.comp_add_right s
  have hb := (ht.const_mul (1/2)).add (ht.comp_neg.const_mul (1/2))
  have h0 : Integrable (fun x => c * integrand ψ d 0 x) volume := by
    apply hb.mono' (show Continuous (fun x => c * integrand ψ d 0 x) by
      unfold integrand; fun_prop).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_pos hc (integrand_pos hp d 0 x)).le]
      exact bound x
  refine ⟨(integrable_const_mul_iff hc.ne'.isUnit _).mp h0,?_⟩
  have h := integral_mono h0 hb bound
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (ht.const_mul (1/2)) (ht.comp_neg.const_mul (1/2)),
    integral_const_mul,integral_const_mul,integral_neg_eq_self (fun x => integrand ψ d L (x+s)),
    integral_add_right_eq_self] at h
  unfold Z
  unfold c at h
  linarith only [h]

theorem change (hκ : 0 < κ) (hd : 0 < d)
    (hp : ∀ x, 0 < ψ x) (he : ∀ x, ψ (-x) = ψ x)
    (h1 : ∀ x, HasDerivAt (fun u => log (ψ u)) (p x) x)
    (h2 : ∀ x, HasDerivAt p (q x) x) (hl : ∀ x, -κ ≤ q x)
    (hi : Integrable (integrand ψ d L) volume) :
    exp (-L^2/(2*(d^2+1/κ))) * Z ψ d 0 ≤ Z ψ d L :=
  (change_with_integrable hκ hd hp he h1 h2 hl hi).2

theorem gaussian_integrable (hκ : 0 < κ) (hd : 0 < d) (L : ℝ) :
    Integrable (integrand (fun x => exp (-κ*x^2/2)) d L) volume := by
  have hg := integrable_exp_neg_mul_sq (show 0 < 1/(2*d^2) by positivity)
  apply hg.mono' (show Continuous (integrand (fun x => exp (-κ*x^2/2)) d L) by
    unfold integrand; fun_prop).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [integrand,Real.norm_of_nonneg (by positivity),show -(1/(2*d^2))*x^2 = -x^2/(2*d^2) by ring]
    exact mul_le_of_le_one_right (exp_pos _).le
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by norm_num)))

theorem gaussian_eq (hκ : 0 < κ) (hd : 0 < d) (L : ℝ) :
    Z (fun x => exp (-κ*x^2/2)) d L =
    exp (-L^2/(2*(d^2+1/κ))) * Z (fun x => exp (-κ*x^2/2)) d 0 := by
  unfold Z
  rw [← integral_add_right_eq_self (integrand (fun x => exp (-κ*x^2/2)) d L) (shift κ d L),
    ← integral_const_mul]
  congr 1
  ext u
  unfold integrand
  rw [sub_zero,← exp_add,← exp_add,← exp_add]
  congr 1
  unfold shift
  field_simp
  ring

#print axioms change
#print axioms gaussian_integrable
#print axioms gaussian_eq
end AppendixB.Weight
