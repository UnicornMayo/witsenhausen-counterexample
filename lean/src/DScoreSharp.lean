import DScoreMass

/-! The score estimate has the best possible constant on the cone of
nondecreasing functions. An explicit extremizer attains equality.
The earlier mass inequality also needs only measurability of its weight. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory NormalTail
set_option maxHeartbeats 1500000

def extremizer (u v x : ℝ) := if x ≤ u then 0 else 1 / φ (min x v)

theorem extremizer_mono {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    Monotone (extremizer u v) := by
  intro x y hxy
  unfold extremizer
  by_cases hx : x ≤ u
  · rw [ite_eq_left hx]
    split
    · exact le_rfl
    exact div_nonneg zero_le_one (phi_pos _).le
  have hx₀ : 0 ≤ min x v := le_min (hu.trans (not_le.mp hx).le) (hu.trans hv.le)
  have h := mul_self_le_mul_self hx₀ (min_le_min_right v hxy)
  rw [ite_eq_right hx,ite_eq_right (show ¬ y ≤ u from fun hy => hx (hxy.trans hy))]
  apply one_div_le_one_div_of_le (phi_pos _)
  unfold φ
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) c_bounds.1.le

theorem extremizer_sq {u v : ℝ} (hv : u < v) :
    Integrable (fun x => (extremizer u v x)^2*φ x) volume ∧
    (∫ x, (extremizer u v x)^2*φ x) = normSq u v := by
  have h (x : ℝ) : weight u v x = extremizer u v x * φ x := by
    unfold weight band extremizer
    rcases le_or_gt x u with hx|hx
    · have hvx := hx.trans hv.le
      simp [mem_Ioc,mem_Ioi,hx,not_lt.mpr hx,not_lt.mpr hvx]
    rcases le_or_gt x v with hy|hy
    · simp [mem_Ioc,mem_Ioi,hx,hy,not_lt.mpr hy,hx.not_ge,
        (phi_pos x).ne']
    simp [mem_Ioc,mem_Ioi,hy,hy.not_ge,hx.not_ge,min_eq_right hy.le,div_eq_mul_inv,mul_comm]
  have he : (fun x => (weight u v x / √(φ x))^2) =
      (fun x => (extremizer u v x)^2*φ x) := by
    funext x
    rw [div_pow,sq_sqrt (phi_pos x).le,h,mul_pow]
    have hp := phi_pos x
    field_simp
  rw [←he]
  exact weight_sq u v

theorem extremizer_integral {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    (∫ x in u..cutoff v, extremizer u v x) = normSq u v := by
  have h := extremizer_mono hu hv
  have h₁ : EqOn (extremizer u v) (fun x => 1/φ x) (Ioc u v) := by
    intro x hx
    rw [extremizer,ite_eq_right hx.1.not_ge,min_eq_left hx.2]
  have h₂ : EqOn (extremizer u v) (fun _ => 1/φ v) (Ioc v (cutoff v)) := by
    intro x hx
    rw [extremizer,ite_eq_right (hv.trans hx.1).not_ge,min_eq_right hx.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (a:=u) (b:=v)) (h.intervalIntegrable (a:=v) (b:=cutoff v)),
    intervalIntegral.integral_of_le hv.le,intervalIntegral.integral_of_le (le_cutoff v),
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
    setIntegral_const,volume_real_Ioc_of_le (le_cutoff v),smul_eq_mul,normSq,cutoff]
  ring

theorem score_optimal {u v K : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    (∀ f : ℝ → ℝ, Monotone f → Integrable (fun x => f x^2*φ x) volume →
      (∫ x in u..cutoff v, f x) ≤ K*√(∫ x, f x^2*φ x)) ↔ √(normSq u v) ≤ K := by
  constructor
  · intro h
    have he := h _ (extremizer_mono hu hv) (extremizer_sq hv).1
    rw [extremizer_integral hu hv, (extremizer_sq hv).2] at he
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr (norm_pos hv))
    rwa [mul_self_sqrt (norm_pos hv).le]
  intro h f hm hi
  exact score_interval hu hv hm hi ((sqrt_nonneg _).trans h)
    ((sqrt_le_iff.mp h).2)

/-- Measurability and the one-sign inequality imply integrability. -/
theorem mass_measurable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b w : Ω → ℝ}
    {g : ℝ → ℝ} {u v m s K A : ℝ}
    (hp : μ+ν ≠ 0) (hb : Measurable b) (hg : AppendixA.Estimator g)
    (hfit : FittedAt (μ+ν) b s g) (hu : 0 ≤ u) (hv : u < v)
    (hk : 0 ≤ K) (hn : normSq u v ≤ K^2) (hm : m ≤ cutoff v) (ht : K*√(AppendixA.risk g s) ≤ A)
    (hw : Measurable w) (hl : ∀ᵐ i ∂μ, 0 ≤ b i ∧ 0 ≤ w i ∧
      exp (A+(u-m)*b i)+w i*exp ((b i)^2/2-m*b i) ≤ 1)
    (hr : ∀ᵐ i ∂ν, b i ≤ 0) :
    (∫ i, w i ∂μ) ≤ ν.real univ * exp (K*√(AppendixA.risk g s)) := by
  refine mass_bound hp hb hg hfit hu hv hk hn hm ht ?_ hl hr
  apply (integrable_const (exp (m^2/2))).mono' hw.aestronglyMeasurable
  filter_upwards [hl] with i hi
  rw [Real.norm_of_nonneg hi.2.1]
  apply le_of_mul_le_mul_right _ (exp_pos ((b i)^2/2-m*b i))
  rw [←exp_add]
  exact le_trans (le_trans (le_add_of_nonneg_left (exp_pos _).le) hi.2.2)
    (one_le_exp_iff.mpr (by linarith only [sq_nonneg (m-b i)]))

#print axioms score_optimal
#print axioms mass_measurable
end AppendixD.Switch
