import MBridgeBinaryBWeightBase

/-! The semiconvex log hypothesis gives a midpoint inequality. Combining
it with the Gaussian shift and AM–GM removes the odd terms exactly. -/
noncomputable section
namespace AppendixB.Weight
open Real Set
set_option maxHeartbeats 1500000

variable {ψ p q : ℝ → ℝ} {κ d L : ℝ}

def shift (κ d L : ℝ) := L*d^2/(d^2+1/κ)

lemma shift_cost (hκ : 0 < κ) (hd : 0 < d) (L : ℝ) :
    -(shift κ d L)^2/(2*d^2) - κ*(shift κ d L-L)^2/2 =
      -L^2/(2*(d^2+1/κ)) := by
  unfold shift
  field_simp
  ring

lemma log_convex (h1 : ∀ x, HasDerivAt (fun u => log (ψ u)) (p x) x)
    (h2 : ∀ x, HasDerivAt p (q x) x) (hl : ∀ x, -κ ≤ q x) :
    ConvexOn ℝ univ (fun u => log (ψ u)+κ*u^2/2) := by
  have df (x : ℝ) : HasDerivAt (fun u => log (ψ u)+κ*u^2/2) (p x+κ*x) x := by
    exact ((h1 x).add ((((hasDerivAt_id' x).pow 2).const_mul κ).div_const 2)).congr_deriv
      (by ring)
  have dg (x : ℝ) : HasDerivAt (fun u => p u+κ*u) (q x+κ) x := by
    exact ((h2 x).add ((hasDerivAt_id' x).const_mul κ)).congr_deriv (by ring)
  exact convexOn_of_hasDerivWithinAt2_nonneg (f':=fun x => p x+κ*x) (f'':=fun x => q x+κ)
    convex_univ (fun y _ => (df y).continuousAt.continuousWithinAt)
    (fun y _ => (df y).hasDerivWithinAt) (fun y _ => (dg y).hasDerivWithinAt)
    (fun y _ => by linarith only [hl y])

lemma shifted_logs (he : ∀ x, ψ (-x) = ψ x)
    (hv : ConvexOn ℝ univ (fun u => log (ψ u)+κ*u^2/2)) (L s u : ℝ) :
    log (ψ u)-κ*(s-L)^2/2 ≤
      1/2*log (ψ (u+s-L)) + 1/2*log (ψ (-u+s-L)) := by
  have h := hv.2 (mem_univ (u+s-L)) (mem_univ (u-s+L))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*(u+s-L)+1/2*(u-s+L) = u by ring] at h
  rw [show -u+s-L = -(u-s+L) by ring, he]
  linarith only [h]

lemma integrand_pos (hp : ∀ x, 0 < ψ x) (d L u : ℝ) :
    0 < integrand ψ d L u := mul_pos (exp_pos _) (hp _)

lemma log_integrand (hp : ∀ x, 0 < ψ x) (d L u : ℝ) :
    log (integrand ψ d L u) = -u^2/(2*d^2)+log (ψ (u-L)) := by
  rw [integrand,log_mul (exp_pos _).ne' (hp _).ne',log_exp]

lemma shifted_pair (hp : ∀ x, 0 < ψ x) (he : ∀ x, ψ (-x) = ψ x)
    (hv : ConvexOn ℝ univ (fun u => log (ψ u)+κ*u^2/2)) (d L s u : ℝ) :
    exp (-s^2/(2*d^2)-κ*(s-L)^2/2) * integrand ψ d 0 u ≤
      1/2*integrand ψ d L (u+s) + 1/2*integrand ψ d L (-u+s) := by
  have hl := integrand_pos hp d L (u+s)
  have hr := integrand_pos hp d L (-u+s)
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show integrand ψ d L (u+s) ∈ Ioi 0 from hl)
    (show integrand ψ d L (-u+s) ∈ Ioi 0 from hr)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  apply (log_le_log_iff (mul_pos (exp_pos _) (integrand_pos hp d 0 u)) (by positivity)).mp
  refine le_trans ?_ hc
  rw [log_mul (exp_pos _).ne' (integrand_pos hp d 0 u).ne', log_exp,
    log_integrand hp, log_integrand hp, log_integrand hp, sub_zero]
  have hg : 1/2*(-(u+s)^2/(2*d^2))+1/2*(-(-u+s)^2/(2*d^2)) =
      -u^2/(2*d^2)+(-s^2/(2*d^2)) := by ring
  linarith only [hg,shifted_logs he hv L s u]

end AppendixB.Weight
