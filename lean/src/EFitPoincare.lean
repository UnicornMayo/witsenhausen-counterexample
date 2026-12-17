import DGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import EFitLaw

/-! A shifted tangent gives a bounded Wirtinger multiplier. No integration
by parts involving a singular cotangent at either endpoint is required. -/
noncomputable section
namespace AppendixE.Fit.Poincare
open MeasureTheory Filter Set Real AppendixD AppendixD.Bayes ProbabilityTheory
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

def lam : ℝ := 0.147449
def k₀ : ℝ := 0.357
def weight (x : ℝ) := gaussianPDFReal 0 25 x
def drift (c x : ℝ) := -x/50 - k₀*tan (k₀*(x-c))

theorem pd (x : ℝ) : HasDerivAt weight (-(x/25)*weight x) x := by
  have h := (((((hasDerivAt_id' x).pow 2).neg).div_const (2*25)).exp).const_mul
    ((√(2*π*25))⁻¹)
  have eq : weight = (fun y : ℝ => (√(2*π*25))⁻¹*exp (-y^2/(2*25))) := by
    ext y
    unfold weight gaussianPDFReal
    norm_num
  rw [eq]
  refine h.congr_deriv ?_
  norm_num
  ring

theorem pp (x : ℝ) : 0 < weight x := by unfold weight gaussianPDFReal; norm_num; positivity
theorem pc : Continuous weight := continuous_iff_continuousAt.mpr fun x => (pd x).continuousAt

theorem dd {L U : ℝ} (hw : U-L ≤ 8.76) {x : ℝ} (hx : x ∈ Icc L U) :
    HasDerivAt (drift ((L+U)/2))
      (-0.02 - k₀^2 * (1+tan (k₀*(x-(L+U)/2))^2)) x := by
  let y := k₀*(x-(L+U)/2)
  have hh : y ∈ Ioo (-(π/2)) (π/2) := by
    unfold y k₀; constructor <;> linarith [hx.1,hx.2,pi_gt_d2]
  have h := hasDerivAt_tan (cos_pos_of_mem_Ioo hh).ne'
  rw [one_div,←inv_one_add_tan_sq (cos_pos_of_mem_Ioo hh).ne',inv_inv] at h
  have hz := h.comp x (((hasDerivAt_id' x).sub_const ((L+U)/2)).const_mul k₀)
  exact ((((hasDerivAt_id' x).neg.div_const 50)).sub (hz.const_mul k₀)).congr_deriv
    (by unfold y;ring)

theorem scalar (p x b u v t : ℝ) (hp : 0 < p) :
    lam*p*u^2 ≤ p*v^2 +
      ((2*lam*(p*u)*u+2*lam*t*v)-
        ((lam*(-0.02-k₀^2*(1+b^2))*t^2+lam*(-x/50-k₀*b)*(2*t*(p*u)))*p-
         lam*(-x/50-k₀*b)*t^2*(-(x/25)*p))/p^2) := by
  rw [←sub_nonneg,←mul_le_mul_iff_right₀ hp,mul_zero]
  have h : 0 ≤ (p*v+lam*t)^2+lam*(p*u-(-x/50-k₀*b)*t)^2+lam*(x*t/50)^2 := by
    unfold lam; positivity
  refine h.trans (le_of_eq ?_)
  field_simp
  unfold lam k₀
  ring

variable {L U : ℝ}
theorem prim {F : ℝ → ℝ} (hc : ContinuousOn F (Icc L U)) (h : L ≤ U) :
    ContinuousOn (fun x => ∫ y in L..x, F y) (Icc L U) ∧
      ∀ x ∈ Ioo L U, HasDerivAt (fun y => ∫ w in L..y, F w) (F x) x := by
  constructor
  · rw [←uIcc_of_le h]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le h]
    exact hc.integrableOn_Icc
  intro x hx
  have hf := hc.mono (show Ioo L U ⊆ Icc L U from Ioo_subset_Icc_self)
  apply intervalIntegral.integral_hasDerivAt_right _
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf x hx)
    (hf.continuousAt (isOpen_Ioo.mem_nhds hx))
  exact (hc.mono (show uIcc L x ⊆ Icc L U by rw [uIcc_of_le hx.1.le];
                                                   exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable

theorem estimate (hw : U-L ≤ 8.76) (hl : L < U) {u f r : ℝ → ℝ}
    (hc : ContinuousOn u (Icc L U)) (hd : ∀ x ∈ Ioo L U, HasDerivAt u (f x) x)
    (hr : ContinuousOn r (Icc L U)) (hv : ∀ x ∈ Ioo L U, f x^2 ≤ r x)
    (hz : (∫ x in L..U, weight x * u x) = 0) :
    (∫ x in L..U, weight x * (lam*u x^2-r x)) ≤ 0 := by
  let T := fun x => ∫ y in L..x, weight y * u y
  let D := drift ((L+U)/2)
  let H := fun x => ∫ y in L..x, weight y * (lam*u y^2-r y)
  let Z := fun x => 2*lam*T x*u x-lam*D x*T x^2/weight x-H x
  have ht : ContinuousOn T (Icc L U) ∧ ∀ x ∈ Ioo L U, HasDerivAt T (weight x*u x) x :=
    prim (pc.continuousOn.mul hc) hl.le
  have hh : ContinuousOn H (Icc L U) ∧ ∀ x ∈ Ioo L U,
      HasDerivAt H (weight x*(lam*u x^2-r x)) x :=
    prim (pc.continuousOn.mul ((continuousOn_const.mul (hc.pow 2)).sub hr)) hl.le
  have hD : ContinuousOn D (Icc L U) := fun _ hx => (dd hw hx).continuousAt.continuousWithinAt
  have hZ : ContinuousOn Z (Icc L U) :=
    (((continuousOn_const.mul ht.1).mul hc).sub (((continuousOn_const.mul hD).mul
      (ht.1.pow 2)).div pc.continuousOn (fun x _ => (pp x).ne'))).sub hh.1
  have hQ (x) (hx : x ∈ Ioo L U) : ∃ y, HasDerivAt Z y x ∧ 0 ≤ y := by
    have d := ht.2 x hx
    have db := dd hw (Ioo_subset_Icc_self hx)
    have h := ((((d.const_mul (2*lam)).mul (hd x hx)).sub
      ((((db.const_mul lam).mul (d.pow 2)).div (pd x) (pp x).ne'))).sub (hh.2 x hx))
    refine ⟨_,h,?_⟩
    simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,drift]
    have hg := scalar (weight x) x (tan (k₀*(x-(L+U)/2))) (u x) (f x) (T x) (pp _)
    linarith only [hg,mul_le_mul_of_nonneg_left (hv x hx) (pp x).le]
  have hm : MonotoneOn Z (Icc L U) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc L U) hZ
    · rw [interior_Icc]; intro x hx; obtain ⟨_,h,_⟩ := hQ x hx; exact h.differentiableAt.differentiableWithinAt
    rw [interior_Icc]; intro x hx; obtain ⟨_,h,hp⟩ := hQ x hx; rwa [h.deriv]
  have hi := hm (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl.le
  have hT : T U = 0 := hz
  simp only [Z,hT,show T L = 0 by unfold T;simp,show H L = 0 by unfold H;simp,
    mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,zero_sub,sub_zero] at hi
  exact neg_nonneg.mp hi

end AppendixE.Fit.Poincare

end

noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Set Real AppendixA AppendixD AppendixD.Bayes Poincare
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {L U : ℝ}

private theorem interval {f : ℝ → ℝ} (hl : L < U) :
    (∫ x, f x ∂group L U) = (source (Icc L U)).toReal⁻¹ * ∫ x in L..U, weight x*f x := by
  unfold weight
  rw [integral_group,ENNReal.toReal_inv,intervalIntegral.integral_of_le hl.le,integral_Icc_eq_integral_Ioc]

theorem fourth {F σ V : ℝ → ℝ} (hl : L < U) (hw : U-L ≤ 8.76)
    (he : F =ᵐ[group L U] σ) (hm : Measurable F) (hb : ∀ᵐ x ∂group L U, |F x| ≤ 0.38)
    (hd : ∀ x ∈ Icc L U, HasDerivAt σ (V x) x ∧ |V x| ≤ 0.047)
    (hs : (∫ x, F x^2 ∂group L U) ≤ 0.0107) :
    (∫ x, F x^4 ∂group L U) ≤ 0.071 * (∫ x, F x^2 ∂group L U) := by
  let _ := group_prob hl
  let ν := ∫ x, F x^2 ∂group L U
  have hp : 0 ≤ ν := integral_nonneg fun x => sq_nonneg _
  have i₁ : Integrable (fun x => F x^2) (group L U) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    nlinarith [abs_nonneg (F x)]
  have i₂ : Integrable (fun x => F x^4) (group L U) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (by linarith)
  let u (x : ℝ) := σ x^2-ν
  let r (x : ℝ) := 4*0.047^2*σ x^2
  have hc : ContinuousOn σ (Icc L U) := fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
  have hz : (∫ x in L..U, weight x * u x) = 0 := by
    have hz' : (∫ x, u x ∂group L U) = 0 := by
      have he' : u =ᵐ[group L U] fun x => F x^2-ν :=
        he.mono fun x hx => by dsimp only [u]; rw [hx]
      rw [integral_congr_ae he',integral_sub i₁ (integrable_const _),integral_const,probReal_univ,one_smul]
      exact sub_self _
    rw [interval hl] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (inv_ne_zero (ENNReal.toReal_pos (group_positive hl)
      (measure_ne_top _ _)).ne')
  have hh := estimate hw hl (u:=u) (f:=fun x => 2*σ x*V x) (r:=r)
    ((hc.pow 2).sub continuousOn_const)
    (fun x hx => (((hd x (Ioo_subset_Icc_self hx)).1.pow 2).sub_const ν).congr_deriv (by norm_num))
    (continuousOn_const.mul (hc.pow 2))
    (fun x hx => by
      have hq := (hd x (Ioo_subset_Icc_self hx)).2
      have ha : V x^2 ≤ 0.047^2 := by nlinarith [abs_nonneg (V x),sq_abs (V x)]
      unfold r; linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (σ x))]) hz
  have hi : (∫ x, lam*u x^2-r x ∂group L U) ≤ 0 := by
    rw [interval hl]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
  have he' : (fun x => lam*u x^2-r x) =ᵐ[group L U] fun x =>
      lam*F x^4-(2*lam*ν+4*0.047^2)*F x^2+lam*ν^2 := by
    filter_upwards [he] with x hx
    unfold u r; rw [hx];ring
  have hq : Integrable (fun x => lam*F x^4-(2*lam*ν+4*0.047^2)*F x^2) (group L U) :=
    (i₂.const_mul _).sub (i₁.const_mul _)
  rw [integral_congr_ae he',integral_add hq (integrable_const _),
    integral_sub (i₂.const_mul _) (i₁.const_mul _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hi
  unfold lam ν at *
  nlinarith only [hi,hp,mul_le_mul_of_nonneg_left hs hp]

variable {S g : ℝ → ℝ} {z y : ℝ}

/-- The actual inward action displacement under the normalized group law,
in either orientation, satisfies all four hypotheses in Lemma E.2. -/
def displacement (hs : Response S g) (hr : Retained S g y L U z) (b : ℝ) (hb : |b| = 1) : Law := by
  have hl := hr.seg.left.trans hr.seg.right
  let _ := group_prob hl
  let F := fun x => b*(S x-z)
  have hm : Measurable F := measurable_const.mul (hs.fit.measurable.sub_const _)
  have hf : ∀ᵐ x ∂group L U, |F x| ≤ 0.38 := by
    filter_upwards [hr.ae] with x hx
    unfold F; rw [abs_mul,hb];linarith
  have h₁ : Integrable S (group L U) := by
    apply (integrable_const (|z|+1)).mono' hs.fit.measurable.aestronglyMeasurable
    filter_upwards [hr.ae] with x hx
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (S x) z]
  have hv : (∫ x, F x ^ 2 ∂group L U) ≤ 0.0107 := by
    apply le_trans _ hr.variance.le
    exact le_of_eq (integral_congr_ae (.of_forall fun x => by
      dsimp only [F]; rw [mul_pow,←sq_abs b,hb,one_pow,one_mul,hr.mean,groupMean]))
  refine ⟨(group L U).map F,Measure.isProbabilityMeasure_map hm.aemeasurable,
    (ae_map_iff hm.aemeasurable (measurableSet_le continuous_id.abs.measurable measurable_const)).mpr hf,?_,?_,?_⟩
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    unfold F
    rw [integral_const_mul,integral_sub h₁ (integrable_const _),integral_const,
      probReal_univ,one_smul,hr.mean,groupMean,sub_self,mul_zero]
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact hv.trans (by norm_num)
  rw [integral_map hm.aemeasurable (by fun_prop),integral_map hm.aemeasurable (by fun_prop)]
  obtain ⟨p,_,hp,hx⟩ := hr.seg.tight hs hr.isolated
  apply fourth (σ:=fun x => b*(branch g y x-z)) (V:=fun x => b*rate g y x) hl hr.length.2 _ hm hf _ hv
  · filter_upwards [group_interior L U] with x hn
    unfold F;rw [hr.seg.agrees hn]
  intro x hn
  obtain ⟨_,hd,ht,_⟩ := (hr.seg.short x hn).smooth hs.fit.regular hs.analytic
  refine ⟨(hd.sub_const z).const_mul b,?_⟩
  rw [abs_mul,hb,one_mul,abs_of_pos (show 0 < rate g y x from ht)]
  linarith [(hx x hn).2,hr.seg.center.low]

#print axioms fourth
#print axioms displacement
end AppendixE.Fit
