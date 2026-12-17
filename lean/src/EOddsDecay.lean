import EOddsLower

/-! A direct finite comparison for the sixth-power decay factor.
Only the endpoint assumption d₀² ≥ 32 is needed. -/
noncomputable section
namespace AppendixE.Odds
open Real AppendixA
set_option maxHeartbeats 2400000

variable {d d₀ d₁ L l h : ℝ}

theorem scaledK_pos (hd : 0 < d) (L : ℝ) :
    0 < scaledK d L := mul_pos (by positivity) (phi_pos _)

theorem decay (h₀ : 5.8 ≤ d₀) (hd : d₀ ≤ d) (hl : |L| ≤ d₀) :
    d^6*scaledK d L ≤ d₀^6*scaledK d₀ L := by
  have hp : 0 < d₀ := by linarith
  have hq : 0 < d := hp.trans_le hd
  let u := (d^2-d₀^2)/(2*d₀^2)
  let w := fun x : ℝ => -((x/2+L/x)^2)/2
  have ha : d ≤ d₀*exp u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp u) hp.le)
    unfold u;field_simp
    nlinarith only [sq_nonneg (d-d₀)]
  have hb : (↑(7:ℕ):ℝ)*u+w d ≤ w d₀ := by
    have h₁ := pow_le_pow_left₀ hp.le hd 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hl.trans hd) 2
    rw [sq_abs] at h₂
    have h₃ : 0 ≤ (d₀^2-32)*d^2+4*(d^2-L^2) :=
      add_nonneg (mul_nonneg (by nlinarith only [h₀]) (sq_nonneg _)) (by linarith only [h₂])
    unfold u w; norm_num; field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) h₃]
  have hc : d^7*exp (w d) ≤ d₀^7*exp (w d₀) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le ha 7) (exp_pos (w d)).le)
    rw [mul_pow,mul_assoc,←exp_nat_mul,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by positivity)
  unfold scaledK phi
  have hf := mul_le_mul_of_nonneg_left hc (show 0 ≤ π/(4*√(2*π)) by positivity)
  unfold w at hf
  refine le_trans (le_of_eq ?_) (hf.trans_eq ?_) <;> ring

theorem sigma_six (h₀ : 5.8 ≤ d₀) (hd : d₀ ≤ d) (hl : |L| ≤ d₀) :
    sigma d₀ d L^2 ≤ (d₀/d)^6 := by
  have hp : 0 < d₀ := by linarith
  have hq : 0 < d := hp.trans_le hd
  have hx := scaledK_pos hp L
  have hy := scaledK_pos hq L
  rw [sigma,sq_sqrt (by positivity),div_pow,div_le_div_iff₀ hx (by positivity),mul_comm]
  exact decay h₀ hd hl

theorem sigma_cube (h₀ : 5.8 ≤ d₀) (hd : d₀ ≤ d) (hl : |L| ≤ d₀) :
    sigma d₀ d L ≤ (d₀/d)^3 := by
  have hh := sigma_six h₀ hd hl
  rw [show (d₀/d)^6=((d₀/d)^3)^2 by ring] at hh
  have hp : 0 < d₀ := by linarith
  have hq : 0 < d := hp.trans_le hd
  exact le_of_sq_le_sq hh (by positivity)

theorem sigma_le (h₀ : 5.8 ≤ d₀) (hd : d₀ ≤ d) (hl : |L| ≤ d₀) :
    sigma d₀ d L ≤ 1 := by
  have hp : 0 < d₀ := by linarith
  have hq : 0 < d := hp.trans_le hd
  exact (sigma_cube h₀ hd hl).trans (pow_le_one₀ (by positivity) ((div_le_one hq).mpr hd))

theorem scaledK_anti (h₀ : 5.8 ≤ d₀) (hd : d₀ ≤ d) (hl : |L| ≤ d₀) :
    scaledK d L ≤ scaledK d₀ L := by
  have hp : 0 < d₀ := by linarith
  have hq : 0 < d := hp.trans_le hd
  exact le_of_mul_le_mul_left ((decay h₀ hd hl).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hd 6) (scaledK_pos hp L).le))
    (by positivity : 0 < d^6)

theorem scaledK_log (hd : 5.8 ≤ d) (hl : -d ≤ l) (hh : l ≤ L) :
    scaledK d L ≤ scaledK d l := by
  have hp : 0 < d := by linarith
  have hx : 0 ≤ d/2+l/d := by
    have hv : -1 ≤ l/d := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  unfold scaledK phi
  gcongr

#print axioms sigma_six
end AppendixE.Odds
