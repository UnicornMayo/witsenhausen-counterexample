import DTwoMills
import DShortDerivative
import DSlopeLaw
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Initial state integrals on half-lines and intervals. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real ProbabilityTheory AppendixA Bayes NormalTail
set_option maxHeartbeats 1100000

def gamma (x : ℝ) := phi (x/5)/5
abbrev left (t : ℝ) := source.restrict (Iio t)
abbrev right (t : ℝ) := source.restrict (Ici t)

theorem gamma_pos (x : ℝ) : 0 < gamma x := by unfold gamma phi; positivity

theorem gamma_pdf (x : ℝ) : gaussianPDFReal 0 25 x = gamma x := by
  have hs : √(25:ℝ) = 5 := by
    rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold gamma phi gaussianPDFReal
  rw [show ((25:NNReal):ℝ) = 25 by norm_num, Real.sqrt_mul (by positivity), hs, sub_zero,
    show -(x^2)/(2*25) = -((x/5)^2)/2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem gamma_int {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂source) = ∫ x in s, f x * gamma x := by
  unfold source
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top) _ hs]
  simp only [toReal_gaussianPDF, smul_eq_mul,gamma_pdf,mul_comm]

theorem change_scale (x : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ici (5*x), f t) = ∫ z in Ici x, 5*f (5*z) := by
  have h : Ici (5*x) = (fun z : ℝ => 5*z) '' Ici x := by
    ext t
    constructor
    · intro ht
      exact ⟨t/5,by change 5*x ≤ t at ht; change x ≤ t/5; linarith,by ring⟩
    rintro ⟨z,hz,rfl⟩
    change x ≤ z at hz
    change 5*x ≤ 5*z
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  rw [h]
  have hd (z : ℝ) (_ : z ∈ Ici x) :
      HasDerivWithinAt (fun t : ℝ => 5*t) 5 (Ici x) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul 5).hasDerivWithinAt (s:=Ici x)
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ici hd
    (fun _ _ _ _ h' => mul_le_mul_of_nonneg_left h' (by norm_num)) f

theorem change_shift {s t : Set ℝ} (hs : MeasurableSet s) (y : ℝ)
    (h : t = (fun z => y+z) '' s) (f : ℝ → ℝ) :
    (∫ x in t, f x) = ∫ z in s, f (y+z) := by
  rw [h]
  have hd (z : ℝ) (_ : z ∈ s) :
      HasDerivWithinAt (fun w => y+w) 1 s z :=
    ((hasDerivAt_id' z).const_add y).hasDerivWithinAt
  simpa only [one_smul] using integral_image_eq_integral_deriv_smul_of_monotoneOn hs hd
    (fun _ _ _ _ h' => add_le_add_right h' y) f

theorem tail_int (x : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂right (5*x)) = ∫ z in Ici x, f (5*z)*φ z := by
  rw [right,gamma_int measurableSet_Ici,change_scale]
  refine setIntegral_congr_fun measurableSet_Ici fun z _ => ?_
  rw [gamma,show 5*z/5=z by ring,normal_phi]
  ring

theorem mass (x : ℝ) : (right (5*x)).real univ = Q x := by
  have hh := tail_int x (fun _ => 1)
  simpa [Q] using hh

theorem Q_pos {x : ℝ} (hx : 0 < x) : 0 < Q x := by
  have hf := NormalTail.phi_pos x
  exact lt_of_lt_of_le (by positivity) (mills x)

theorem right_pos {x : ℝ} (hx : 0 < x) : 0 < right (5*x) univ := by
  have hf := Q_pos hx
  rw [← mass x,measureReal_def] at hf
  exact (ENNReal.toReal_pos_iff.mp hf).1

theorem left_pos (t : ℝ) : 0 < left t univ := by
  rw [left,Measure.restrict_apply_univ]
  rw [source,gaussianReal_apply_eq_integral _ (by norm_num),ENNReal.ofReal_pos]
  exact (integral_pos_iff_support_of_nonneg (fun x => gaussianPDFReal_nonneg _ _ x)
    (integrable_gaussianPDFReal _ _).integrableOn).mpr (by
      rw [Function.support_eq_univ (fun x => (gaussianPDFReal_pos _ _ x (by norm_num)).ne'),
        Measure.restrict_apply_univ]
      simp)

theorem state_int : Integrable (fun t => t) source :=
  (memLp_id_gaussianReal' (μ:=0) (v:=25) 2 (by norm_num)).integrable (by norm_num)
theorem state_sq_int : Integrable (fun t => t^2) source :=
  (memLp_id_gaussianReal' (μ:=0) (v:=25) 2 (by norm_num)).integrable_sq

theorem shift_int (b : ℝ) : Integrable (fun t => (t-b)^2) source := by
  apply ((state_sq_int.sub (state_int.const_mul (2*b))).add (integrable_const (b^2))).congr
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only [Pi.sub_apply,Pi.add_apply]
  ring

theorem max_shift_int (b : ℝ) : Integrable (fun t => max (t-b) 0 ^2) source := by
  apply (shift_int b).mono_nonneg (by fun_prop) (Filter.Eventually.of_forall fun t => sq_nonneg _)
  refine Filter.Eventually.of_forall fun t => ?_
  rcases le_total (t-b) 0 with hh|hh
  · rw [max_eq_right hh]; simpa using sq_nonneg (t-b)
  rw [max_eq_left hh]

end AppendixD.Force
