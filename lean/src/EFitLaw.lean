import EFitMoment

noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Real AppendixA Set
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Inward displacement on one side, with its conditional probability law. -/
structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, |x| ≤ 0.38
  zero : (∫ x, x ∂μ) = 0
  small : (∫ x, x^2 ∂μ) ≤ 0.011
  fourth : (∫ x, x^4 ∂μ) ≤ 0.071*(∫ x, x^2 ∂μ)

attribute [instance] Law.prob
namespace Law
variable (M : Law)

def ν := ∫ z, z^2 ∂M.μ
def m₃ := ∫ z, z^3 ∂M.μ
def m₄ := ∫ z, z^4 ∂M.μ
def t := M.m₃/M.ν
def v := M.m₄/M.ν
def amp (x : ℝ) := ∫ z, ker z x ∂M.μ
def vel (x : ℝ) := ∫ z, z*ker z x ∂M.μ
def rem (x : ℝ) := ∫ z, R z x ∂M.μ
def velR (x : ℝ) := ∫ z, R' z x ∂M.μ

theorem pos : 0 ≤ M.ν := integral_nonneg fun _ => sq_nonneg _
theorem p4 : 0 ≤ M.m₄ := integral_nonneg fun x => by positivity
theorem int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f M.μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s:=Icc (-0.38:ℝ) 0.38))
  exact (integrable_const C).mono' hf.aestronglyMeasurable (M.support.mono fun _ hx => hC _ (abs_le.mp hx))

theorem zero_ae (h : M.ν = 0) : ∀ᵐ x ∂M.μ, x = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (f:=fun x : ℝ => x^2)
    (fun x => sq_nonneg x) (M.int (by fun_prop))).mp h
  filter_upwards [hz] with x hx
  exact sq_eq_zero_iff.mp hx

theorem mom3 : M.ν*M.t=M.m₃ := by
  unfold t
  by_cases h : M.ν = 0
  · rw [h,zero_mul]
    show 0 = ∫ z, z^3 ∂M.μ
    symm
    exact integral_eq_zero_of_ae (by filter_upwards [M.zero_ae h] with x hx; simp [hx])
  exact mul_div_cancel₀ _ h

theorem mom4 : M.ν*M.v=M.m₄ := by
  unfold v
  by_cases h : M.ν = 0
  · rw [h,zero_mul]
    exact le_antisymm M.p4 (by have := M.fourth; change M.m₄ ≤ _ * M.ν at this; linarith)
  exact mul_div_cancel₀ _ h

theorem moments : M.t ^ 2 ≤ M.v ∧ M.v ≤ 0.071 := by
  rcases M.pos.eq_or_lt with h|h
  · simp [v,t,←h]; norm_num
  have hp : 0 ≤ ∫ x, (x^2-M.t*x)^2 ∂M.μ := integral_nonneg (fun x => sq_nonneg _)
  simp_rw [show ∀ x : ℝ, (x^2-M.t*x)^2 = x^4-2*M.t*x^3+M.t^2*x^2 by intro;ring] at hp
  have h2 := M.int (f:=fun x => x^2) (by fun_prop)
  have h3 := M.int (f:=fun x => x^3) (by fun_prop)
  have h4 := M.int (f:=fun x => x^4) (by fun_prop)
  rw [integral_add (M.int (by fun_prop)) (h2.const_mul _),
    integral_sub h4 (h3.const_mul _),integral_const_mul,integral_const_mul] at hp
  change 0 ≤ M.m₄-2*M.t*M.m₃+M.t^2*M.ν at hp
  rw [←M.mom3,←M.mom4] at hp
  refine ⟨(mul_le_mul_iff_right₀ h).mp (by linarith),?_⟩
  rw [←mul_le_mul_iff_right₀ h,M.mom4,mul_comm M.ν]
  exact M.fourth

theorem lower (x : ℝ) : 0.9945 ≤ M.amp x := by
  have h : (∫ z, x*z-z^2/2+1 ∂M.μ) ≤ M.amp x :=
    integral_mono (M.int (by fun_prop)) (M.int (by unfold ker; fun_prop)) (fun z => add_one_le_exp _)
  rw [integral_add (M.int (by fun_prop)) (integrable_const _),
    integral_sub (M.int (by fun_prop)) (M.int (by fun_prop)),integral_const_mul,M.zero,
    integral_div,integral_const,probReal_univ,one_smul] at h
  linarith only [M.small,h]

theorem amp_split (x : ℝ) : M.amp x = 1+M.ν*f M.t M.v x+M.rem x := by
  have hu : (∫ z, U z x ∂M.μ) = 1+M.ν*f M.t M.v x := by
    unfold U
    rw [integral_add (M.int (by fun_prop)) (M.int (by fun_prop)),
      integral_add (M.int (by fun_prop)) (M.int (by fun_prop)),
      integral_add (M.int (by fun_prop)) (M.int (by fun_prop)),
      integral_add (M.int (by fun_prop)) (M.int (by fun_prop)),integral_const,probReal_univ,one_smul]
    simp only [integral_mul_const,M.zero]
    change 1+0*x+M.ν*b2 x+M.m₃*b3 x+M.m₄*b4 x = _
    rw [←M.mom3,←M.mom4]; unfold f; ring
  unfold rem R
  rw [integral_sub (M.int (by unfold ker; fun_prop)) (M.int (by unfold U; fun_prop)),hu]
  unfold amp;ring

theorem vel_split (x : ℝ) : M.vel x = M.ν*fp M.t M.v x+M.velR x := by
  have hu : (∫ z, V z x ∂M.μ) = M.ν*fp M.t M.v x := by
    unfold V
    rw [integral_add (M.int (by fun_prop)) (M.int (by fun_prop)),
      integral_add (M.int (by fun_prop)) (M.int (by fun_prop)),
      integral_add (M.int (by fun_prop)) (M.int (by fun_prop))]
    simp only [integral_mul_const,M.zero]
    change 0+M.ν*x+M.m₃*b2 x+M.m₄*b3 x = _
    rw [←M.mom3,←M.mom4]; unfold fp; ring
  unfold velR R'
  rw [integral_sub (M.int (by unfold ker; fun_prop)) (M.int (by unfold V; fun_prop)),hu]
  unfold vel;ring

theorem diff_aux {F G : ℝ → ℝ → ℝ} (hc : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    (hd : Continuous (fun z : ℝ × ℝ => G z.1 z.2))
    (hf : ∀ x z, HasDerivAt (fun t => F t z) (G x z) x) (x : ℝ) :
    HasDerivAt (fun y => ∫ z, F y z ∂M.μ) (∫ z, G x z ∂M.μ) x := by
  have ca (y : ℝ) : Continuous (F y) := hc.comp (continuous_const.prodMk continuous_id)
  have cb (y : ℝ) : Continuous (G y) := hd.comp (continuous_const.prodMk continuous_id)
  have h := isCompact_Icc (a:=x-1) (b:=x+1) |>.prod (isCompact_Icc (a:=(-0.38:ℝ)) (b:=0.38))
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn hd.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=M.μ) (F:=F) (F':=G)
    (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1))
    (.of_forall fun y => (ca y).aestronglyMeasurable) (M.int (ca x)) (cb x).aestronglyMeasurable
    (M.support.mono fun z hz y hy => hC (y,z) ⟨hy,abs_le.mp hz⟩)
    (integrable_const C) (.of_forall fun z y _ => hf y z)).2

theorem diff_amp (x : ℝ) : HasDerivAt M.amp (M.vel x) x := by
  apply M.diff_aux (F:=fun y z => ker z y) (G:=fun y z => z*ker z y)
    (by unfold ker; fun_prop) (by unfold ker;fun_prop)
  intro y z
  exact (((hasDerivAt_id' y).mul_const z).sub_const (z^2/2)).exp.congr_deriv (by unfold ker;ring)

theorem diff_vel (x : ℝ) : HasDerivAt M.vel (∫ z, z^2*ker z x ∂M.μ) x := by
  apply M.diff_aux (F:=fun y z => z*ker z y) (G:=fun y z => z^2*ker z y)
    (by unfold ker; fun_prop) (by unfold ker;fun_prop)
  intro y z
  exact ((((hasDerivAt_id' y).mul_const z).sub_const (z^2/2)).exp.const_mul z).congr_deriv
    (by unfold ker;ring)

theorem diff_rem (x : ℝ) : HasDerivAt M.rem (M.velR x) x := by
  have he : M.rem = fun y => M.amp y-(1+M.ν*f M.t M.v y) := by
    funext y; rw [M.amp_split]; ring
  rw [he]
  exact ((M.diff_amp x).sub (((df M.t M.v x).const_mul M.ν).const_add 1)).congr_deriv
    (by rw [M.vel_split];ring)

theorem cont_rem : Continuous M.rem :=
  continuous_iff_continuousAt.mpr fun x => (M.diff_rem x).continuousAt

theorem cont_velR : Continuous M.velR := by
  have he : M.velR = fun y => M.vel y-M.ν*fp M.t M.v y := by
    funext y; rw [M.vel_split]; ring
  rw [he]
  exact continuous_iff_continuousAt.mpr fun x => ((M.diff_vel x).sub
    ((dfp M.t M.v x).const_mul M.ν)).continuousAt

end Law
end AppendixE.Fit
