import EOddsFBand

/-! Transfer of the two component inequalities to the exact heat
coefficients, differentiated twice with respect to the log ratio. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Rank AppendixA Fit.Pair
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

theorem kernel_term (d L x : ℝ) : w₁ d L x + w₂ d L x = -kernel d L x := by
  have hs : 0 < End.Heat.ratio d L x := exp_pos _
  unfold w₁ w₂ kernel frac q End.Heat.w
  field_simp;ring

theorem kernel_full (d L : ℝ) {p : ℝ → ℝ} (hp : Continuous p)
    (hi : Integrable (fun x => p x*phi x) volume) :
    (∫ x, p x*w₁ d L x)+(∫ x, p x*w₂ d L x) = -(∫ x, kernel d L x*p x) := by
  have h₁ : Integrable (fun x => p x*w₁ d L x) volume := by
    refine hi.mono (by unfold w₁ frac End.Heat.w End.Heat.ratio phi;fun_prop) (.of_forall fun x => ?_)
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (phi_pos x)]
    exact mul_le_mul_of_nonneg_left (Wabs d L x).2.1 (abs_nonneg _)
  have h₂ : Integrable (fun x => p x*w₂ d L x) volume := by
    refine hi.mono (by unfold w₂ frac End.Heat.w End.Heat.ratio phi;fun_prop) (.of_forall fun x => ?_)
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (phi_pos x)]
    exact mul_le_mul_of_nonneg_left (Wabs d L x).2.2 (abs_nonneg _)
  rw [←integral_add h₁ h₂,←integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [←mul_add,kernel_term,mul_neg]
  ring

theorem alpha_joint (d L : ℝ) :
    deriv (End.Heat.alpha d) L + deriv (deriv (End.Heat.alpha d)) L =
      -d*∫ x, kernel d L x*P₂ d x := by
  rw [(alpha_two d L).first.deriv,(alpha_two d L).second.deriv,←mul_add]
  have hi : Integrable (fun x => End.Heat.p₂ d x*phi x) volume := by
    convert (Free.centered (-d) (-1) d (-1) 0).1 using 1
    funext x;unfold End.Heat.p₂ Free.quartic;ring
  rw [kernel_full d L (by unfold End.Heat.p₂;fun_prop) hi]
  have he (x : ℝ) : kernel d L x*End.Heat.p₂ d x = 2*(kernel d L x*P₂ d x) := by
    unfold End.Heat.p₂ P₂ Fit.b2;ring
  simp_rw [he,integral_const_mul];ring

theorem beta_joint (d L : ℝ) :
    deriv (End.Heat.beta d) L + deriv (deriv (End.Heat.beta d)) L =
      -d*∫ x, kernel d L x*P₃ d x := by
  rw [(beta_two d L).first.deriv,(beta_two d L).second.deriv,←mul_add]
  have hi : Integrable (fun x => End.Heat.p₃ d x*phi x) volume := by
    convert (Free.centered 3 (-3*d) 0 d (-1)).1 using 1
    funext x;unfold End.Heat.p₃ Free.quartic;ring
  rw [kernel_full d L (by unfold End.Heat.p₃;fun_prop) hi]
  have he (x : ℝ) : kernel d L x*End.Heat.p₃ d x = 6*(kernel d L x*P₃ d x) := by
    unfold End.Heat.p₃ P₃ Fit.b2 Fit.b3;ring
  simp_rw [he,integral_const_mul];ring

theorem kernel_int (P : Fit.Pair) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun y => phi y*f y) volume) :
    Integrable (fun y => kernel P.d P.L y*f y) volume := by
  refine (hi.norm.const_mul 2).mono' (by unfold kernel q End.Heat.ratio phi;fun_prop)
    (.of_forall fun x => ?_)
  have he : kernel P.d P.L x ≤ 2*phi x := by
    have ht : 0 < End.Heat.ratio P.d P.L x := exp_pos _
    have hu : q P.d P.L x ≤ 1 := by
      rw [q,div_le_iff₀ (by positivity)]
      nlinarith
    have hp := phi_pos x
    have hn : 0 ≤ q P.d P.L x := by unfold q;positivity
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ 2*phi x*q P.d P.L x)
      (show 1/(1+End.Heat.ratio P.d P.L x) ≤ 1 by rw [div_le_iff₀ (by positivity)];linarith)).trans
        (mul_le_of_le_one_right (by positivity) hu)
  have hk : 0 ≤ kernel P.d P.L x := by
    have hp := phi_pos x
    unfold kernel q End.Heat.ratio;positivity
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hk,abs_of_pos (phi_pos x)]
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq (by ring)

theorem kernel_combo (P : Fit.Pair) (a b c : ℝ)
    (ht : ∀ B : ℝ, 0 ≤ B → B < 1 → 0 ≤ a+b*F₂ P.d (P.center B) B+c*F₃ P.d (P.center B) B) :
    0 ≤ a*(∫ y, kernel P.d P.L y) + b*(∫ y, kernel P.d P.L y*P₂ P.d y) +
      c*(∫ y, kernel P.d P.L y*P₃ P.d y) := by
  let J := combo P.d a 0 0 b c
  have hm : Measurable J := by unfold J combo P₀ P₁ P₂ P₃ Fit.b2 Fit.b3;fun_prop
  have hi : Integrable (fun y => phi (y-P.d/2)*J y) volume := by
    simpa only [one_mul,add_sub_cancel,J] using
      (combo_avg P.d a 0 0 b c (P.d/2) 1).1.comp_sub_right (P.d/2)
  have ht' : Fit.Mixture.Test P.psi (fun y => phi (y-P.d/2)*J y) := by
    intro u hu
    apply P.tilted u hu J
    intro B hl hh
    unfold J
    rw [(combo_avg _ _ _ _ _ _ _ _).2,sq_sqrt (sub_nonneg.mpr hh.le),sub_sub_cancel]
    simpa [model] using ht B hl hh
  have hr := Fit.Mixture.transfer (by unfold psi;fun_prop) (by unfold phi;fun_prop) hi ht' 3
  have hp : 0 ≤ ∫ y, kernel P.d P.L y*J y := by
    have he (x) : kernel P.d P.L x*J x =
        (2*P.scale)*(Fit.Mixture.K (P.psi x)^3*(phi (x-P.d/2)*J x)) := by rw [kernel_eq];ring
    simp_rw [he,integral_const_mul]
    exact mul_nonneg (by unfold Fit.Pair.scale;positivity) hr
  have int (a b c : ℝ) : Integrable (fun y => kernel P.d P.L y*combo P.d a 0 0 b c y) volume := by
    apply kernel_int P (by unfold combo P₀ P₁ P₂ P₃ Fit.b2 Fit.b3; fun_prop)
    simpa only [one_mul,zero_add] using (combo_avg P.d a 0 0 b c 0 1).1
  have h₁ : Integrable (kernel P.d P.L) volume := by simpa [combo] using int 1 0 0
  have h₂ : Integrable (fun y => kernel P.d P.L y*P₂ P.d y) volume := by simpa [combo] using int 0 1 0
  have h₃ : Integrable (fun y => kernel P.d P.L y*P₃ P.d y) volume := by simpa [combo] using int 0 0 1
  have he (x) : kernel P.d P.L x*J x = a*kernel P.d P.L x +
      b*(kernel P.d P.L x*P₂ P.d x)+c*(kernel P.d P.L x*P₃ P.d x) := by unfold J combo;ring
  have hab : Integrable (fun x => a*kernel P.d P.L x+b*(kernel P.d P.L x*P₂ P.d x)) volume :=
    (h₁.const_mul _).add (h₂.const_mul _)
  simp_rw [he] at hp
  rw [integral_add hab (h₃.const_mul _),integral_add (h₁.const_mul _) (h₂.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hp
  exact hp

#print axioms kernel_combo
end AppendixE.Odds.Arc
