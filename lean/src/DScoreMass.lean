import DScorePosterior
import DScoreBounds
import DSlopeLaw

/-! The switch mass estimate from the fitted receiver identity.
The population need not be supported on finitely many actions. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory AppendixA
set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b w : Ω → ℝ}
variable {g : ℝ → ℝ} {u v m s K A : ℝ}

theorem mass_bound (hp : μ+ν ≠ 0) (hb : Measurable b) (hg : Estimator g)
    (hfit : FittedAt (μ+ν) b s g) (hu : 0 ≤ u) (hv : u < v)
    (hk : 0 ≤ K) (hn : normSq u v ≤ K^2) (hm : m ≤ cutoff v) (ht : K*√(risk g s) ≤ A)
    (hw : Integrable w μ) (hl : ∀ᵐ i ∂μ, 0 ≤ b i ∧ 0 ≤ w i ∧
      exp (A+(u-m)*b i)+w i*exp ((b i)^2/2-m*b i) ≤ 1)
    (hr : ∀ᵐ i ∂ν, b i ≤ 0) :
    (∫ i, w i ∂μ) ≤ ν.real univ * exp (K*√(risk g s)) := by
  let T := K*√(risk g s)
  let f := fun i => tiltAt b (cutoff v) i - exp T * tiltAt b u i
  have hi (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (tilt_int hb _).sub ((tilt_int hb _).const_mul _)
  have he : (∫ i, f i ∂μ) + (∫ i, f i ∂ν) ≤ 0 := by
    rw [← integral_add_measure (hi μ) (hi ν)]
    unfold f
    rw [integral_sub (tilt_int hb _) ((tilt_int hb _).const_mul _),integral_const_mul]
    exact sub_nonpos.mpr (score_bound hp hb hg hfit hu hv hk hn)
  refine Branch.posterior (m:=cutoff v) hu ht ?_ hr hw (fun _ => rfl) (hi μ) (hi ν) he
  filter_upwards [hl] with i h
  have ha := mul_le_mul_of_nonneg_right hm h.1
  exact le_trans (add_le_add (exp_le_exp.mpr (by linarith only [ha]))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ha])) h.2.1)) h.2.2

theorem fit_of_bayes {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {S : ℝ → ℝ}
    (hg : Bayes.Fitted ρ S g) (s : ℝ) : FittedAt ρ (fun x => s-S x) s g := by
  intro y
  have h := hg.mean y
  rw [Bayes.posterior_integral hg.measurable,eq_div_iff (Bayes.den_pos hg.measurable y).ne'] at h
  simp only [sub_sub_cancel,mul_comm (S _)]
  exact h

theorem mass_first (hp : μ+ν ≠ 0) (hb : Measurable b) (hg : Estimator g)
    (hfit : FittedAt (μ+ν) b s g) (ht : 4.29*√(risk g s) ≤ 4.18)
    (hw : Integrable w μ) (hl : ∀ᵐ i ∂μ, 0 ≤ b i ∧ 0 ≤ w i ∧
      exp (4.18+(5/8-2.418)*b i)+w i*exp ((b i)^2/2-2.418*b i) ≤ 1)
    (hr : ∀ᵐ i ∂ν, b i ≤ 0) :
    (∫ i, w i ∂μ) ≤ ν.real univ * exp (4.29*√(risk g s)) :=
  mass_bound hp hb hg hfit (by norm_num) (by norm_num) (by norm_num)
    score_first.2.2 score_first.1.le ht hw hl hr

theorem mass_second (hp : μ+ν ≠ 0) (hb : Measurable b) (hg : Estimator g)
    (hfit : FittedAt (μ+ν) b s g) (ht : 7.90*√(risk g s) ≤ 3.64)
    (hw : Integrable w μ) (hl : ∀ᵐ i ∂μ, 0 ≤ b i ∧ 0 ≤ w i ∧
      exp (3.64+(7/4-3)*b i)+w i*exp ((b i)^2/2-3*b i) ≤ 1)
    (hr : ∀ᵐ i ∂ν, b i ≤ 0) :
    (∫ i, w i ∂μ) ≤ ν.real univ * exp (7.90*√(risk g s)) :=
  mass_bound hp hb hg hfit (by norm_num) (by norm_num) (by norm_num)
    score_second.2.2 score_second.1.le ht hw hl hr

#print axioms fit_of_bayes
#print axioms mass_first
#print axioms mass_second
end AppendixD.Switch
