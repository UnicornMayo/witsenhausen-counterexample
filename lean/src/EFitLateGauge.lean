import EFitTerminalTests
import EOddsIntegral

/-! For the late policy the affine hazard estimate is strong enough on
its own. No tail table or subdivision is needed. -/
noncomputable section
namespace AppendixE.Fit.Stop
open Real MeasureTheory Set AppendixA AppendixD AppendixD.Bayes
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500

theorem surv_space (x : ℝ) : Short.surv x = Space.G x := by
  rw [Space.G,←Short.surv_Q,show 5*(x/5)=x by ring]

theorem late_hazard {p q l d v : ℝ} (hp : 0 < p) (hq : p ≤ q) (hd : 0 ≤ d)
    (hv : v ≤ exp l) (he : 1 ≤ v*d)
    (hh : l+d ≤ (q-p)*Space.H ((p+q)/2)/25) :
    Space.G q * exp l ≤ mass p q := by
  have h : exp l+1 ≤ exp ((q-p)*Space.H ((p+q)/2)/25) := by
    apply le_trans _ (exp_le_exp.mpr hh)
    rw [exp_add]
    linarith only [he,mul_le_mul_of_nonneg_right hv hd,
      mul_le_mul_of_nonneg_left (add_one_le_exp d) (exp_pos l).le]
  rw [mass,Odds.delta]
  linarith only [mul_le_mul_of_nonneg_right h (Space.G_pos (hp.trans_le hq)).le,
    Space.hazard_ratio hp hq]

theorem late_gauges (z r : ℝ) (hz : z ∈ Icc 17 26) (hr : r ∈ Icc 2.16 4.81) :
    Gauges lateL (Short.surv (z+r)) 7.241 (lateH r) z (z+r) := by
  rw [surv_space]
  have hh := mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hr.1)
  refine ⟨Space.G_pos (by linarith only [hz.1,hr.1]),?_,?_⟩
  · apply late_hazard (v:=24) (d:=0.042) (by linarith [hz.1]) (by linarith [hr.1])
      (by norm_num) _ (by norm_num)
    · unfold lateL Space.H
      linarith only [hz.1,hr.1,hh,sq_nonneg (r-2.16)]
    have ht := pow_le_pow_left₀ (by norm_num) (Scalar.E6 1.60 (by norm_num)) 2
    rw [←exp_nat_mul] at ht
    apply le_trans (b:= exp (↑(2:ℕ)*1.60))
    · linarith only [ht]
    rw [exp_le_exp];norm_num [lateL]
  apply late_hazard (v:=40) (d:=0.025) (by linarith [hz.1]) (by linarith [hr.1])
      (by norm_num) _ (by norm_num)
  · unfold lateL lateH Space.H
    norm_num [div_eq_mul_inv]
    linarith only [hz.1,hr.1,hh,sq_nonneg (r-3.26)]
  have ht := pow_le_pow_left₀ (by norm_num) (Scalar.E6 1.85 (by norm_num)) 2
  rw [←exp_nat_mul] at ht
  apply le_trans (b:= exp (↑(2:ℕ)*1.85))
  · linarith only [ht]
  rw [exp_le_exp];unfold lateL lateH;norm_num [div_eq_mul_inv];linarith only [hr.1]

#print axioms late_gauges
end AppendixE.Fit.Stop
