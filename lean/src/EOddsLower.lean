import EOddsMoment

/-! Both oriented overlap estimates use the same third-power integral.
The lower estimate holds for arbitrary log odds and positive spacing. -/
noncomputable section
namespace AppendixE.Odds
open Real MeasureTheory Space AppendixA
set_option maxHeartbeats 2200000

variable {d m n L : ℝ}

theorem core_lower (hd : 0 < d) (L : ℝ) :
    (1-1/d^2)*exp (-L^2/(2*d^2)) * (π/8) ≤ ∫ t, core d L t := by
  let c := exp (-L^2/(2*d^2))
  have hc : 0 < c := exp_pos _
  have hp (t : ℝ) : c * (2*K t^3-(t^2*K t^3)/d^2) ≤ core d L t + core d L (-t) := by
    have ht (x : ℝ) : c*(1+(-(x^2+2*x*L)/(2*d^2))) ≤ exp (-(((x+L)/d)^2)/2) := by
      rw [show -(((x+L)/d)^2)/2 = -L^2/(2*d^2)+(-(x^2+2*x*L)/(2*d^2)) by field_simp;ring,
        exp_add]
      exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) hc.le
    rw [core,core,K_neg,←add_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (add_le_add (ht t) (ht (-t))) (pow_nonneg (K_pos t).le 3))
    ring
  have h₁ : Integrable (fun t => 2*K t^3-(t^2*K t^3)/d^2) volume :=
    (K3_int.const_mul _).sub (K_moment_bound.1.div_const _)
  have hi := core_int d L
  have hh := integral_mono (h₁.const_mul c) (hi.add hi.comp_neg) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self, integral_const_mul,
    integral_sub (K3_int.const_mul _) (K_moment_bound.1.div_const _),
    integral_const_mul, K_third, integral_div] at hh
  have hb := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right moment_strict.le (sq_nonneg d)) hc.le
  change (1-1/d^2)*c*(π/8) ≤ _
  simp only [div_eq_mul_inv] at hh hb ⊢
  linarith only [hh,hb]

theorem massK_lower (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    (1-1/d^2) * (relative m n * cap d (log (m/n))) ≤ massK d m n := by
  rw [massK_eq hd hm hn]
  have hp := relative_pos hm n
  have hv := phi_pos (d/2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (core_lower hd _) (by positivity))
  unfold cap; ring

theorem oriented (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hl : |log (m/n)| ≤ d) :
    ((1-1/d^2)*scaledK d (log (m/n)) ≤ massK d m n/m ∧ massK d m n/m ≤ scaledK d (log (m/n))) ∧
    ((1-1/d^2)*scaledK d (-log (m/n)) ≤ massK d m n/n ∧ massK d m n/n ≤ scaledK d (-log (m/n))) := by
  have ha := massK_lower hd hm hn
  have hb := massK_le hd hm hn hl
  rw [scaledK_eq hd,scaledK_eq hd,neg_neg,
    show cap d (-log (m/n)) = cap d (log (m/n)) by unfold cap;rw [neg_sq],
    le_div_iff₀ hm,div_le_iff₀ hm,le_div_iff₀ hn,div_le_iff₀ hn]
  constructor
  · unfold relative at ha hb
    constructor <;> linarith only [ha,hb]
  rw [relative_swap hm hn] at ha hb
  constructor <;> linarith only [ha,hb]

#print axioms oriented
end AppendixE.Odds
