import DSlopeGrowth
import DSlopeScore

/-! Integration by parts against the Gaussian, including the weight z²+1/4. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA Filter Topology
set_option maxHeartbeats 2200000

def envelope (C z : ℝ) := C*(1+z^2)^2*phi z
def flux (m : ℝ → ℝ) (a b z : ℝ) := (a+b*z^2)*m z*phi z
def drift (m u : ℝ → ℝ) (a b z : ℝ) :=
  ((a+b*z^2)*(u z-z*m z)+2*b*(z*m z))*phi z

theorem envelope_formula (C z : ℝ) :
    envelope C z = C*(Free.basis 0 z+2*Free.basis 2 z+Free.basis 4 z) := by
  unfold envelope Free.basis
  ring

theorem env_integrable (C : ℝ) : Integrable (envelope C) volume := by
  apply ((((Free.integ 0).add ((Free.integ 2).const_mul 2)).add (Free.integ 4)).const_mul C).congr
  exact Eventually.of_forall fun x => (envelope_formula C x).symm

theorem env_vanish (C : ℝ) : Tendsto (envelope C) (cocompact ℝ) (𝓝 0) := by
  have h := (((Free.vanish 0).add ((Free.vanish 2).const_mul 2)).add (Free.vanish 4)).const_mul C
  rw [mul_zero,zero_add,zero_add,mul_zero] at h
  exact h.congr' (Eventually.of_forall fun x => (envelope_formula C x).symm)

variable {m u : ℝ → ℝ} {C a b : ℝ}

theorem flux_diff (hd : ∀ z, HasDerivAt m (u z) z) (a b z : ℝ) :
    HasDerivAt (flux m a b) (drift m u a b z) z := by
  have h := (((hasDerivAt_id' z).pow 2).const_mul b).const_add a
  exact ((h.mul (hd z)).mul (Free.dphi z)).congr_deriv (by
    simp only [Pi.pow_apply,Pi.mul_apply,drift]
    ring)

theorem coefficients (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (z M U : ℝ) (hm : |M| ≤ C*(1+z^2))
    (hu : |U| ≤ C*(1+z^2)) (hz : |z*M| ≤ C*(1+z^2)) :
    |(a+b*z^2)*M| ≤ 4*C*(1+z^2)^2 ∧
    |(a+b*z^2)*(U-z*M)+2*b*(z*M)| ≤ 4*C*(1+z^2)^2 := by
  have hn : 0 ≤ a+b*z^2 := add_nonneg ha.1 (mul_nonneg hb.1 (sq_nonneg _))
  have hw : a+b*z^2 ≤ 1+z^2 := add_le_add ha.2 (mul_le_of_le_one_left (sq_nonneg _) hb.2)
  have h1 := mul_le_mul hw hm (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hw ((abs_sub _ _).trans (add_le_add hu hz)) (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul (show 2*b ≤ 2*(1+z^2) by nlinarith [hb.2]) hz (abs_nonneg _) (by positivity)
  constructor
  · rw [abs_mul,abs_of_nonneg hn]
    linarith only [h1,mul_nonneg hC (sq_nonneg (1+z^2))]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hn,abs_mul,abs_of_nonneg (show 0 ≤ 2*b by linarith [hb.1])]
    linarith only [h2,h3]

theorem integration (hd : ∀ z, HasDerivAt m (u z) z) (hu : Measurable u)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (he : ∀ z, |m z| ≤ C*(1+z^2) ∧
      |u z| ≤ C*(1+z^2) ∧ |z*m z| ≤ C*(1+z^2)) :
    Integrable (drift m u a b) volume ∧ (∫ z, drift m u a b z) = 0 := by
  have hm : Continuous m := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hh (z : ℝ) := coefficients ha hb hC z (m z) (u z) (he z).1 (he z).2.1 (he z).2.2
  have hi : Integrable (drift m u a b) volume := by
    apply (env_integrable (4*C)).mono' (by unfold drift phi; fun_prop)
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,drift,abs_mul,abs_of_pos (phi_pos z)]
    exact mul_le_mul_of_nonneg_right (hh z).2 (phi_pos z).le
  have ht : Tendsto (flux m a b) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (env_vanish (4*C))
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,flux,abs_mul,abs_of_pos (phi_pos z)]
    exact mul_le_mul_of_nonneg_right (hh z).1 (phi_pos z).le
  refine ⟨hi,?_⟩
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto (flux_diff hd a b) hi
    (ht.mono_left atBot_le_cocompact) (ht.mono_left atTop_le_cocompact)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ → ℝ}

theorem fit_estimator (hs : Measurable S) : Estimator (fit ν S) :=
  ⟨(continuous_iff_continuousAt.mpr fun y => (fit_score hs y).continuousAt).measurable,fit_growth hs⟩

theorem fit_integration (hs : Measurable S) (s : ℝ)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    let g := fit ν S
    let f := drift (err g s) (fun z => variance ν S g (s+z)) a b
    Integrable f volume ∧ (∫ z, f z) = 0 := by
  let g := fit ν S
  have hd (z : ℝ) : HasDerivAt (err g s) (variance ν S g (s+z)) z := by
    exact (((fit_score (ν:=ν) hs (s+z)).comp z ((hasDerivAt_id' z).const_add s)).sub_const s).congr_deriv
      (by simp only [g,mul_one])
  obtain ⟨K,hK,hk⟩ := (fit_estimator (ν:=ν) hs).err_sq s
  obtain ⟨B,hB,hh⟩ := variance_growth (ν:=ν) hs
  let C := K+1+2*B*(1+s^2)
  refine integration hd ((variance_measurable hs).comp (measurable_const.add measurable_id))
    ha hb (C:=C) (by unfold C; positivity) ?_
  intro z
  have hc : K+1 ≤ C := by unfold C; linarith only [show 0 ≤ 2*B*(1+s^2) by positivity]
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+z^2 by positivity)
  have hm : (err g s z)^2 ≤ K*(1+z^2) := hk z
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [h1,hm,sq_nonneg (err g s z-1),sq_nonneg (err g s z+1),
      sq_nonneg (err g s z),sq_nonneg z]
  · rw [abs_of_nonneg (var_nonneg _ _ _ _)]
    apply (hh (s+z)).trans
    have hq : 1+(s+z)^2 ≤ 2*(1+s^2)*(1+z^2) := by nlinarith [sq_nonneg (s-z),sq_nonneg (s*z)]
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hq hB,show 0 ≤ (K+1)*(1+z^2) by positivity]
  · rw [abs_le]
    constructor <;> linarith only [h1,hm,sq_nonneg (z-err g s z),sq_nonneg (z+err g s z),
      sq_nonneg (err g s z),sq_nonneg z]

#print axioms fit_integration
end AppendixD.Bayes
