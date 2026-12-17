import ESpaceRatio

/-! Tail estimates for the two true adjacent masses. -/
noncomputable section
namespace AppendixE.Space
open Real Set AppendixA AppendixA.Finish AppendixD.Force
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

variable {p q r a b x y h t : ℝ} {S g : ℝ → ℝ} {m z w : ℝ}

private theorem tail (hp : 0 < p) (h : 4.25 ≤ q-p)
    (ht : exp (-(4.25*H (p+2.125)/25)) ≤ t) :
    G q ≤ t*G p := by
  apply (G_anti (by linarith : p+4.25 ≤ q)).trans
  have h₁ := hazard_ratio hp (y:=p+4.25) (by linarith)
  rw [show (p+4.25-p)*H ((p+(p+4.25))/2)/25=4.25*H (p+2.125)/25 by
    unfold H; ring] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (G_pos hp).le)
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact h₁

theorem Violation.light (c : Violation S g m b p q r z w) : G r ≤ M q r := by
  obtain ⟨_,_,hq,_,_,_,hr,_⟩ := c.cuts
  have ht : exp (-(4.25*H (q+2.125)/25)) ≤ 0.5 := by
    apply (exp_le_exp.mpr (show -(4.25*H (q+2.125)/25) ≤ -2 by unfold H; linarith)).trans
    apply exp_upper <;> norm_num [trial]
  unfold M
  linarith only [tail (by linarith) hr ht]

theorem Violation.heavy (c : Violation S g m b p q r z w) : 0.001 ≤ M p q := by
  obtain ⟨hp,ht,_,_,hq,_,_,_⟩ := c.cuts
  have h : exp (-(4.25*H (p+2.125)/25)) ≤ 0.30 := by
    apply (exp_le_exp.mpr (show -(4.25*H (p+2.125)/25) ≤ -1.25 by unfold H; linarith)).trans
    apply exp_upper <;> norm_num [trial]
  have hg : 0.005 ≤ phi (14.70/5) := by
    have hs : √(2*π) ≤ 2.51 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d4]⟩
    have he : 0.013 ≤ exp (-((14.70/5)^2)/2) := by
      apply exp_lower <;> norm_num [trial]
    rw [phi,le_div_iff₀ (by positivity)]
    linarith
  have ha := hazard_upper (by norm_num : (0:ℝ) < 14.70)
  unfold gamma at ha
  unfold M
  linarith only [ha,hg,G_anti ht.le, tail (by linarith) hq h]

private theorem upper_block (hp : 0 < p) (hq : 9.70 ≤ q)
    (ht : q ≤ 20.80) (hr : 4.25 ≤ r-q)
    (hu : p < q) (hh : 0 < h) (hs : h ≤ H p)
    (he : exp ((q^2-p^2)/50) ≤ x)
    (htail : exp (-(4.25*H (q+2.125)/25)) ≤ t)
    (hk : x*22.01 ≤ h*402*(1-t)) :
    L p q r ≤ 6 := by
  have hq' : 0 < q := by linarith
  have h₁ : q+25/q ≤ 22.01 := by
    field_simp
    linarith only [ht,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ht)]
  have h₂ : gamma p = exp ((q^2-p^2)/50)*gamma q := by
    unfold gamma phi
    rw [←mul_div_assoc,←mul_div_assoc,←exp_add]
    ring_nf
  have h₃ : h*G p ≤ (x*22.01)*G q := by
    apply (mul_le_mul_of_nonneg_right hs (G_pos hp).le).trans
    apply (hazard hp).trans
    rw [h₂,mul_left_comm,mul_assoc x]
    apply mul_le_mul he _ (by have := gamma_pos q; positivity)
      ((exp_pos _).le.trans he)
    exact (hazard_upper hq').trans (mul_le_mul_of_nonneg_right h₁ (G_pos hq').le)
  have hqr : q < r := by linarith
  have h₄ := tail hq' hr htail
  have he' : 402 ≤ exp 6 := by apply exp_lower <;> norm_num [trial]
  rw [L,log_le_iff_le_exp (div_pos (M_pos hu) (M_pos hqr)),div_le_iff₀ (M_pos hqr)]
  apply le_trans _ (mul_le_mul_of_nonneg_right he' (M_pos hqr).le)
  apply le_of_mul_le_mul_left _ hh
  unfold M
  linarith only [h₃,mul_le_mul_of_nonneg_right hk (G_pos hq').le,
    mul_le_mul_of_nonneg_left h₄ hh.le,mul_pos hh (G_pos hq')]

theorem Violation.ratio_upper (c : Violation S g m b p q r z w) : L p q r ≤ 6 := by
  obtain ⟨hp,_,hq,ht,hu,hl,hr,_⟩ := c.cuts
  have hx : q^2-p^2 ≤ 8.20*(2*q-8.20) := by
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ q-8.20) (by linarith : q-8.20 ≤ p) 2]
  have hb (h x t : ℝ) := upper_block (h:=h) (x:=x) (t:=t) (by linarith : 0 < p) hq.le ht.le hr (by linarith : p < q)
  rcases le_total q 17 with h|h
  · apply hb (h:=5.38) (x:=69) (t:=0.11) (by norm_num) (by unfold H; linarith) _ _ (by norm_num)
    · apply (exp_le_exp.mpr (show (q^2-p^2)/50 ≤ 4.2312 by linarith)).trans
      apply exp_upper <;> norm_num [trial]
    apply (exp_le_exp.mpr (show -(4.25*H (q+2.125)/25) ≤ -2.28 by unfold H; linarith)).trans
    apply exp_upper <;> norm_num [trial]
  rcases le_total q 20 with h'|h'
  · apply hb (h:=10.64) (x:=185) (t:=0.033) (by norm_num) (by unfold H; linarith) _ _ (by norm_num)
    · apply (exp_le_exp.mpr (show (q^2-p^2)/50 ≤ 5.2152 by linarith)).trans
      apply exp_upper <;> norm_num [trial]
    apply (exp_le_exp.mpr (show -(4.25*H (q+2.125)/25) ≤ -3.44 by unfold H; linarith)).trans
    apply exp_upper <;> norm_num [trial]
  apply hb (h:=13.43) (x:=240) (t:=0.021) (by norm_num) (by unfold H; linarith) _ _ (by norm_num)
  · apply (exp_le_exp.mpr (show (q^2-p^2)/50 ≤ 5.4776 by linarith)).trans
    apply exp_upper <;> norm_num [trial]
  apply (exp_le_exp.mpr (show -(4.25*H (q+2.125)/25) ≤ -3.91 by unfold H; linarith)).trans
  apply exp_upper <;> norm_num [trial]

#print axioms Violation.ratio_upper
#print axioms Violation.heavy
end AppendixE.Space
