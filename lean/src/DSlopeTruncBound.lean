import DSlopeTrunc

/-! One integrated polynomial derivative gives the centered variance
bound. The remainder has the right sign on the whole truncated interval. -/
noncomputable section
namespace AppendixD.Trunc
open Real Set MeasureTheory
set_option maxHeartbeats 2100000

def H (p b x : ℝ) := x*(b^2-x^2)*(1+p*x^2/5)*w p 0 x
def dH (p b x : ℝ) := b^2*raw p 0 0 x-(3+2*p*b^2/5)*raw p 0 2 x -
  p^2/5*x^4*(b^2-x^2)*w p 0 x

theorem derivative_H (p b x : ℝ) : HasDerivAt (H p b) (dH p b x) x := by
  have h := hasDerivAt_id' x
  have h1 := (h.pow 2).const_sub (b^2)
  have h2 := (((h.pow 2).const_mul p).div_const 5).const_add 1
  exact (((h.mul h1).mul h2).mul (w_diff p 0 x)).congr_deriv (by
    simp only [Pi.mul_apply,Pi.pow_apply,dH,raw]
    ring)

theorem centered_bound {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) :
    V p b 0 ≤ b^2/(3+2*p*b^2/5) := by
  have hn : -b ≤ b := by linarith
  have hc : Continuous (dH p b) := by unfold dH raw w; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative_H p b x) (hc.intervalIntegrable (-b) b)
  have hx : H p b b = 0 := by simp [H]
  have hy : H p b (-b) = 0 := by simp [H]
  rw [hx,hy,sub_zero,intervalIntegral.integral_of_le hn,← integral_Icc_eq_integral_Ioc] at hi
  have h : (∫ x in Icc (-b) b, dH p b x) ≤
      ∫ x in Icc (-b) b, b^2*raw p 0 0 x-(3+2*p*b^2/5)*raw p 0 2 x := by
    apply integral_mono_ae hc.integrableOn_Icc
      (((raw_int _ _ _ _).const_mul _).sub ((raw_int _ _ _ _).const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x ht
    have hn' : 0 ≤ b^2-x^2 := sub_nonneg.mpr (sq_le_sq' ht.1 ht.2)
    unfold dH
    exact sub_le_self _ (mul_nonneg (by positivity) (pos _ _ _).le)
  rw [hi,integral_sub ((raw_int _ _ _ _).const_mul _) ((raw_int _ _ _ _).const_mul _),
    integral_const_mul,integral_const_mul] at h
  apply le_trans (sub_le_self _ (sq_nonneg (mean p b 0)))
  rw [div_le_div_iff₀ (mass hb p 0) (by positivity)]
  unfold M
  linarith only [h]

theorem upper {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (t : ℝ) :
    V p b t ≤ b^2/(3+2*p*b^2/5) := by
  rcases le_total 0 t with h|h
  · exact (decreasing hb p (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h).trans (centered_bound hb hp)
  rw [← reflection hb p t]
  exact (decreasing hb p (mem_Ici.mpr le_rfl) (mem_Ici.mpr (neg_nonneg.mpr h))
    (neg_nonneg.mpr h)).trans (centered_bound hb hp)

#print axioms upper
end AppendixD.Trunc
