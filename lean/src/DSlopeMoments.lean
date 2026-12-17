import DSlopeLaw

noncomputable section
namespace AppendixD.Bayes
open Real MeasureTheory Set ProbabilityTheory AppendixA
set_option maxHeartbeats 1600000

variable {ν : Measure ℝ} {S g : ℝ → ℝ} {a b s : ℝ}

structure Band (ν : Measure ℝ) (S : ℝ → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable S
  support : ∀ᵐ x ∂ν, S x ∈ Icc a b

theorem Band.int [IsFiniteMeasure ν] (h : Band ν S a b) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable (fun x => f (S x)) ν := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a b) hf.continuousOn
  apply (integrable_const C).mono' (hf.measurable.comp h.measurable).aestronglyMeasurable
  filter_upwards [h.support] with x hx using hC _ hx

theorem Band.post (h : Band ν S a b) (y : ℝ) : Band (posterior ν S y) S a b :=
  ⟨h.measurable,(posterior_ac ν S y).ae_le h.support⟩

theorem Band.mean [IsProbabilityMeasure ν] (h : Band ν S a b) :
    (∫ x, S x ∂ν) ∈ Icc a b := by
  have hi : Integrable S ν := h.int continuous_id
  have h1 := integral_mono_ae (integrable_const a) hi (h.support.mono fun _ hx => hx.1)
  have h2 := integral_mono_ae hi (integrable_const b) (h.support.mono fun _ hx => hx.2)
  simpa only [mem_Icc,integral_const,probReal_univ,one_smul] using And.intro h1 h2

theorem Band.square [IsProbabilityMeasure ν] (h : Band ν S a b) (c : ℝ) :
    (∫ x, (S x-c)^2 ∂ν) =
      (∫ x, (S x-(∫ x, S x ∂ν))^2 ∂ν) + ((∫ x, S x ∂ν)-c)^2 := by
  let m := ∫ x, S x ∂ν
  have hi : Integrable S ν := h.int continuous_id
  have hx : Integrable (fun x => (S x-m)^2) ν :=
    h.int (f:=fun u => (u-m)^2) (by fun_prop)
  have hz : Integrable (fun x => S x-m) ν := hi.sub (integrable_const _)
  have hh : Integrable (fun x => (S x-m)^2 + 2*(m-c)*(S x-m)) ν := hx.add (hz.const_mul _)
  have e : (fun x => (S x-c)^2) =
      fun x => (S x-m)^2+2*(m-c)*(S x-m)+(m-c)^2 := by ext x; ring
  rw [e,integral_add hh (integrable_const _),integral_add hx (hz.const_mul _),
    integral_const_mul,integral_sub hi (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  unfold m
  ring

variable [IsProbabilityMeasure ν]

theorem Fitted.bounded (hf : Fitted ν S g) (h : Band ν S a b) (y : ℝ) :
    g y ∈ Icc a b := by
  let _ := post_prob (ν:=ν) hf.measurable y
  rw [hf.mean]
  exact (h.post y).mean

theorem Fitted.square (hf : Fitted ν S g) (h : Band ν S a b) (y c : ℝ) :
    (∫ x, (S x-c)^2 ∂posterior ν S y) = variance ν S g y+(g y-c)^2 := by
  let _ := post_prob (ν:=ν) hf.measurable y
  rw [(h.post y).square,← hf.mean]
  rfl

theorem Fitted.midpoint (hf : Fitted ν S g) (h : Band ν S a b) (y : ℝ) :
    variance ν S g y+(g y-(a+b)/2)^2 ≤ (b-a)^2/4 := by
  let _ := post_prob (ν:=ν) hf.measurable y
  rw [← hf.square h]
  have hp : Integrable (fun x => (S x-(a+b)/2)^2) (posterior ν S y) :=
    (h.post y).int (f:=fun u => (u-(a+b)/2)^2) (by fun_prop)
  have hl := integral_mono_ae hp (integrable_const ((b-a)^2/4)) (by
    filter_upwards [(h.post y).support] with x hx
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)])
  simpa using hl

theorem var_nonneg (ν : Measure ℝ) (S g : ℝ → ℝ) (y : ℝ) :
    0 ≤ variance ν S g y := integral_nonneg fun _ => sq_nonneg _

theorem Fitted.var_le (hf : Fitted ν S g) (h : Band ν S a b) (y : ℝ) :
    variance ν S g y ≤ (b-a)^2/4 := by
  linarith only [hf.midpoint h y,sq_nonneg (g y-(a+b)/2)]

theorem Fitted.var_int (hf : Fitted ν S g) (h : Band ν S a b) (s : ℝ) :
    Integrable (fun z => variance ν S g (s+z)) noise :=
  (integrable_const ((b-a)^2/4)).mono_nonneg
    (hf.var_measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => var_nonneg _ _ _ _)
    (Filter.Eventually.of_forall fun _ => hf.var_le h _)

omit [IsProbabilityMeasure ν] in
theorem Fitted.monotone (hf : Fitted ν S g) : Monotone g :=
  monotone_of_hasDerivAt_nonneg hf.score (var_nonneg ν S g)

theorem Fitted.kernel (hf : Fitted ν S g) (h : Band ν S a b) (s z T : ℝ) :
    kernel ν S s z T = variance ν S g (s+z)+(g (s+z)-s)^2-T*(g (s+z)-s) := by
  let _ := post_prob (ν:=ν) hf.measurable (s+z)
  have hp := h.post (s+z)
  have hi : Integrable S (posterior ν S (s+z)) := hp.int continuous_id
  have hs : Integrable (fun x => S x-s) (posterior ν S (s+z)) := hi.sub (integrable_const _)
  have hq : Integrable (fun x => (S x-s)^2) (posterior ν S (s+z)) :=
    hp.int (f:=fun u => (u-s)^2) (by fun_prop)
  unfold Bayes.kernel
  rw [show (fun x => (S x-s)*(S x-s-T)) = fun x => (S x-s)^2-T*(S x-s) by ext x; ring,
    integral_sub hq (hs.const_mul T),hf.square h,integral_const_mul,integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul,← hf.mean]

#print axioms Fitted.kernel
end AppendixD.Bayes
