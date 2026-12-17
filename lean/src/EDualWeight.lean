import EOddsKernel
import EHeatTransfer
import EHeatScore
import EDualCells

/-! Dual integration under the first derivative of the logistic
weight. The same score eliminates the separate normalization term. -/
noncomputable section
namespace AppendixE.Dual
open Real MeasureTheory Filter Set Topology AppendixA End.Heat Odds.Arc
set_option maxHeartbeats 4500000
set_option maxRecDepth 8500
variable {d L x r u : ℝ} {P Q V : ℝ → ℝ}

def W (d L x : ℝ) := phi x*q d L x
def H (d L x : ℝ) := x+d*(1-ratio d L x)/(1+ratio d L x)
def Valid (d L u : ℝ) (P Q V : ℝ → ℝ) := ∀ x : ℝ,
    0 ≤ u*(d-x)-P x + H d L x*Q x - V x

theorem qbox (d L x : ℝ) : q d L x ∈ Icc (0:ℝ) 1 := by
  have ht : 0 < ratio d L x := exp_pos _
  unfold q
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩

theorem Wpos (d L x : ℝ) : 0 ≤ W d L x := mul_nonneg (phi_pos _).le (qbox d L x).1
theorem Wi (d L : ℝ) : Fit.Flat (W d L) :=
  Fit.Mod.unit (fun x => (qbox d L x).1) (fun x => (qbox d L x).2) phi Fit.flat_phi

theorem derivW (d L x : ℝ) : HasDerivAt (W d L) (-H d L x*W d L x) x := by
  have hr : HasDerivAt (ratio d L) (-d*ratio d L x) x := by
    simpa only [mul_one,neg_mul,ratio] using!
      (((((hasDerivAt_id' x).sub_const (d/2)).const_mul d).const_sub L).exp).congr_deriv
        (show exp (L-d*(x-d/2)) * -(d*1) = -d*exp (L-d*(x-d/2)) by ring)
  have h : 0 < ratio d L x := exp_pos _
  refine ((Free.dphi x).mul (hr.div ((hr.const_add 1).pow 2)
    (by dsimp;positivity))).congr_deriv ?_
  simp only [W,q,H,Pi.div_apply,Pi.pow_apply]
  field_simp
  ring

theorem intKernel (d L : ℝ) : Integrable (kernel d L) volume := by
  have hf : Continuous (kernel d L) := by unfold kernel q ratio phi;fun_prop (disch:=intros;positivity)
  apply (Odds.phi_law.3.const_mul 2).mono_nonneg hf.aestronglyMeasurable
  · exact .of_forall fun x => by unfold kernel q ratio; have := phi_pos x; positivity
  exact .of_forall fun x => by
    have ht : 0 < ratio d L x := exp_pos _
    have hv := phi_pos x
    unfold kernel
    exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (qbox d L x).1)
      (one_div_le_one_div_of_le (by norm_num) (by linarith : (1:ℝ) ≤ 1+ratio d L x) |>.trans
        (by norm_num))).trans (mul_le_of_le_one_right (by positivity) (qbox d L x).2)

theorem intP (h : Integrable (fun x => P x*phi x) volume) (d L : ℝ) :
    Integrable (fun x => P x*W d L x) volume := by
  have hc : Continuous (q d L) := by unfold q ratio;fun_prop (disch:=intros;positivity)
  simp only [W,←mul_assoc]
  exact h.mul_bdd (g:=q d L) hc.aestronglyMeasurable (c:=1)
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (qbox d L x).1];exact (qbox d L x).2)

theorem integrate (h : Valid d L u P Q V) (hi : Integrable (fun x => P x*phi x) volume)
    (hm : Fit.Mod Q) (hd : ∀ x, HasDerivAt Q (V x) x) :
    (∫ x, P x*W d L x) ≤ u*d*(∫ x, kernel d L x) := by
  let B (x : ℝ) := W d L x*(Q x-u)
  let b (x : ℝ) := -H d L x*W d L x*(Q x-u)+W d L x*V x
  have hh (x : ℝ) : HasDerivAt B (b x) x := (derivW d L x).mul ((hd x).sub_const u)
  have hv : Tendsto B (cocompact ℝ) (𝓝 0) := ((hm.sub (Fit.Mod.const u)) _ (Wi d L)).vanish
  rw [cocompact_eq_atBot_atTop] at hv
  have hl := (hv.mono_left le_sup_right).sub ((hv.mono_left le_sup_left).comp tendsto_neg_atTop_atBot)
  have ha := (intKernel d L).const_mul (u*d)
  have hp := intP hi d L
  rw [← integral_const_mul,← sub_nonneg,← integral_sub ha hp]
  rw [sub_zero] at hl
  refine le_of_tendsto_of_tendsto hl
    (intervalIntegral_tendsto_integral (ha.sub hp) tendsto_neg_atTop_atBot tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (neg_le_self ht)
    (fun x _ => (hh x).continuousAt.continuousWithinAt)
    (fun x _ => (hh x).hasDerivWithinAt) (ha.sub hp).integrableOn ?_
  intro x _
  have he : d*kernel d L x = (d-x+H d L x)*W d L x := by
    have hx : 0 < ratio d L x := exp_pos _
    rw [kernel,H,W]
    field_simp;ring
  simp only [b]
  linarith only [mul_nonneg (h x) (Wpos d L x),congrArg (fun z => u*z) he]

#print axioms integrate
end AppendixE.Dual
