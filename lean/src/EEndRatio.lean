import EEndMass

/-! A reflection proof for the upper bound on the log mass ratio.
No differentiation of interval masses is needed. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes AppendixD.Switch
set_option maxHeartbeats 1600000

private theorem paired {q : ℝ} (hq : 0 ≤ q) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    γ (q-u) + γ (q-v) ≤ exp (q*(u+v)/25)*(γ (q+u)+γ (q+v)) := by
  let A (s : ℝ) := exp (q*s/25)
  let B (s : ℝ) := exp (-s^2/50)
  have hm (s t : ℝ) (hs : 0 ≤ s) (h : s ≤ t) : A s ≤ A t ∧ B t ≤ B s :=
    ⟨exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hq]),
      exp_le_exp.mpr (by nlinarith only [pow_le_pow_left₀ hs h 2])⟩
  have h₁ (s : ℝ) : γ (q-s) = γ q*(A s*B s) := by
    rw [sub_eq_add_neg,γ_shift]
    unfold A B drift; rw [←exp_add]; ring_nf
  have h₂ (s t : ℝ) : exp (q*(s+t)/25)*γ (q+s) = γ q*(A t*B s) := by
    rw [γ_shift,mul_left_comm]
    unfold A B drift; rw [←exp_add,←exp_add]; ring_nf
  have hc : A u*B u+A v*B v ≤ A v*B u+A u*B v := by
    rcases le_total u v with h|h
    · obtain ⟨ha,hb⟩ := hm u v hu h
      linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    obtain ⟨ha,hb⟩ := hm v u hv h
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [h₁,h₁,mul_add,h₂,add_comm u v,h₂,←mul_add,←mul_add]
  exact mul_le_mul_of_nonneg_left hc (γ_pos _).le

theorem comparison {q W : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ W) :
    (∫ x in q-W..q, γ x) ≤ exp (q*W/25)*(∫ x in q..q+W, γ x) := by
  let f (x : ℝ) := γ (q-x)
  let g (x : ℝ) := γ (q+x)
  have hf : Continuous f := γ_cont.comp (continuous_const.sub continuous_id')
  have hg : Continuous g := γ_cont.comp (continuous_const.add continuous_id')
  have hi (F : ℝ → ℝ) (hF : Continuous F) :
      IntervalIntegrable (fun x => F x+F (W-x)) volume 0 W :=
    (hF.add (hF.comp (continuous_const.sub continuous_id'))).intervalIntegrable _ _
  have hj (F : ℝ → ℝ) (hF : Continuous F) :
      (∫ x in 0..W, F x+F (W-x)) = 2*(∫ x in 0..W, F x) := by
    rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
      (show IntervalIntegrable (fun x => F (W-x)) volume 0 W from
        (hF.comp (continuous_const.sub continuous_id')).intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,two_mul]
  have hk := intervalIntegral.integral_mono_on hw (hi f hf) ((hi g hg).const_mul (exp (q*W/25)))
    (fun x hx => by
      have hz := paired hq x (W-x) hx.1 (sub_nonneg.mpr hx.2)
      rwa [show x+(W-x)=W by ring] at hz)
  rw [intervalIntegral.integral_const_mul,hj f hf,hj g hg] at hk
  unfold f g at hk
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,intervalIntegral.integral_comp_add_left,
    add_zero] at hk
  linarith only [hk]

theorem widths {z : ℝ} (hz : 7.30 ≤ z) :
    width z ≤ N z-z ∧ N z-z ≤ width (N z) := by
  have hn : z < N z := by linarith [gap_lower z]
  have h₁ : R z ≤ R (N z) := mono_R (by
    rw [abs_of_pos (by linarith : 0 < z+6.8),abs_of_pos (by linarith : 0 < N z+6.8)]
    linarith)
  have h₂ : R (-z) ≤ R (-N z) := mono_R (by
    rw [abs_of_neg (by linarith : -z+6.8 < 0),abs_of_neg (by linarith : -N z+6.8 < 0)]
    linarith)
  unfold width
  rw [gap]
  exact ⟨add_le_add le_rfl h₂,add_le_add h₁ le_rfl⟩

theorem log_pos {z : ℝ} (hl : 7.30 ≤ z) : 0 ≤ L z := by
  let q := right z
  have hq : 10.544 ≤ q := by unfold q right; linarith [floor z]
  have hm : 3*γ q ≤ M z := by
    rw [m_integral]
    calc
      _ = (∫ _ in q-3..q, γ q) := by rw [intervalIntegral.integral_const,smul_eq_mul];ring
      _ ≤ (∫ x in q-3..q, γ x) := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable _ _) (γ_cont.intervalIntegrable _ _)
        intro x hx
        unfold γ NormalTail.φ
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by unfold NormalTail.c; positivity)
        rw [exp_le_exp]
        nlinarith only [pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ x) hx.2 2]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval _ (by linarith) le_rfl
          (.of_forall fun x => (γ_pos x).le) (γ_cont.intervalIntegrable _ _)
        unfold q
        linarith [width_bound z,length z]
  have ht : tail q ≤ 3*γ q := by
    rw [tail_eq]
    have hu : 0 ≤ NormalTail.Q (q/5) := by rw [←tail_eq];exact measureReal_nonneg
    unfold γ
    linarith only [NormalTail.mills_upper (q/5),mul_le_mul_of_nonneg_right hq hu,hu]
  unfold L
  rw [le_log_iff_exp_le (div_pos (m_pos _) (m_pos _)),exp_zero,le_div_iff₀ (m_pos _),one_mul]
  unfold q at ht hm
  linarith only [mass_next z,ht,hm,show 0 ≤ tail (right (N z)) from measureReal_nonneg]

theorem log_upper {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) :
    |L z| ≤ (N z-z)*((N z-z)/2-2.65) := by
  obtain ⟨ha,hb⟩ := widths hl
  have hp : 0 ≤ right z := by unfold right; linarith [floor z]
  have hw : 0 ≤ width z := by linarith [width_bound z]
  have he := comparison hp hw
  rw [show right z-width z = left z by linarith [length z],←m_integral] at he
  have hm : (∫ x in right z..right z+width z, γ x) ≤ M (N z) := by
    rw [m_integral,step]
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith)
    · have hx := length (N z)
      rw [step] at hx
      linarith
    · exact .of_forall fun x => (γ_pos x).le
    exact γ_cont.intervalIntegrable _ _
  rw [abs_of_nonneg (log_pos hl)]
  apply le_trans (b:=right z*width z/25)
  · rw [L,log_le_iff_le_exp (div_pos (m_pos _) (m_pos _)),div_le_iff₀ (m_pos _)]
    exact he.trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  have hs := mul_le_mul_of_nonneg_left ha hp
  have ht := mul_le_mul_of_nonneg_left (gap_ratio hl hu) (hw.trans ha)
  linarith only [hs,ht]

theorem reflected (z : ℝ) : N (-N z) = -z := by
  apply left_strict.injective
  rw [step]
  have hh := step z
  unfold left right at *
  rw [neg_neg]
  linarith

theorem even_mass (z : ℝ) : M (-z) = M z := by
  have he : (fun x => γ (-x)) = γ := by
    funext x; unfold γ NormalTail.φ; rw [neg_div,neg_sq]
  have hh := intervalIntegral.integral_comp_neg (a:=left z) (b:=right z) γ
  rw [he,show -right z = left (-z) by unfold right left; rw [neg_neg];ring,
    show -left z = right (-z) by unfold left right;ring] at hh
  rw [m_integral,m_integral,hh]

theorem flip_log (z : ℝ) : L (-N z) = -L z := by
  rw [L,L,reflected,even_mass,even_mass,
    show M (N z)/M z = (M z/M (N z))⁻¹ by rw [inv_div],log_inv]

#print axioms log_upper
end AppendixE.End.Ref
