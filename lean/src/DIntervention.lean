import DRefit
import DPointAddition
/-! A constant replacement on a right half-line under a general state law. -/
noncomputable section
namespace AppendixD.HalfLine
open MeasureTheory Set AppendixA Bayes Overlap
set_option maxHeartbeats 1700000
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {S T g H : ℝ → ℝ} {a t : ℝ}

def cost (a : ℝ) (g : ℝ → ℝ) (x s : ℝ) := a*(s-x)^2 + risk g s
def move (a : ℝ) (S : ℝ → ℝ) (x : ℝ) := a*(S x-x)^2
abbrev left (μ : Measure ℝ) (t : ℝ) := μ.restrict (Iio t)
abbrev right (μ : Measure ℝ) (t : ℝ) := μ.restrict (Ici t)

/-- Finite optimal policies compared to all finite measurable competitors.
The inner integrability condition rules out a divergent real risk integral. -/
structure Optimal (μ : Measure ℝ) (a : ℝ) (S g : ℝ → ℝ) : Prop where
  sender : Measurable S
  receiver : Measurable g
  section_int : ∀ᵐ x ∂μ, Integrable (riskAt g (S x)) volume
  finite : Integrable (fun x => cost a g x (S x)) μ
  compare : ∀ T h : ℝ → ℝ, Measurable T → Measurable h →
    (∀ᵐ x ∂μ, Integrable (riskAt h (T x)) volume) →
    Integrable (fun x => cost a h x (T x)) μ →
    (∫ x, cost a g x (S x) ∂μ) ≤ ∫ x, cost a h x (T x) ∂μ

theorem cut (μ : Measure ℝ) (t : ℝ) : left μ t + right μ t = μ := by
  simpa only [compl_Iio] using Measure.restrict_add_restrict_compl
    (μ:=μ) (s:=Iio t) measurableSet_Iio

lemma constant_risk (d s : ℝ) : risk (fun _ => d) s = (d-s)^2 := by
  unfold risk riskAt err
  rw [integral_const_mul,phi_integral,mul_one]

omit [IsFiniteMeasure μ] in
lemma const_joint (hs : Measurable S) (d : ℝ) (hi : Integrable (fun x => (d-S x)^2) μ) :
    joint μ S (fun _ => d) := by
  apply joint_of hs measurable_const
  · exact Filter.Eventually.of_forall fun x => Tail.int_phi.const_mul ((d-S x)^2)
  · simp_rw [constant_risk]
    exact hi

lemma const_mean (hn : 0 < ν univ) (d y : ℝ) : mean ν (fun _ => d) y = d := by
  apply mul_right_cancel₀ (pos hn (measurable_const (a:=d)) y).ne'
  rw [mean_mul hn measurable_const,integral_const_mul]
  rfl

/-- No ordering of the preceding actions is required to control this integral. -/
lemma penalty_integrable (hm : 0 < μ univ) (hn : 0 < ν univ)
    (hs : Measurable S) (d : ℝ) (hi : Integrable (fun x => (d-S x)^2) μ) :
    Integrable (charge μ ν S (fun _ => d)) volume := by
  let T := fun _ : ℝ => d
  have hj := const_joint hs d hi
  have hh : Integrable (loss μ S T) volume := Integrable.integral_prod_right hj
  have ht : Measurable T := measurable_const
  have hc : Measurable (charge μ ν S T) :=
    (((mean_meas hn ht).sub (mean_meas hm hs)).pow_const 2).mul
      (((den_meas hm hs).mul (den_meas hn ht)).div ((den_meas hm hs).add (den_meas hn ht)))
  apply hh.mono_nonneg hc.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y =>
      mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (pos hm hs y).le (pos hn ht y).le)
        (add_nonneg (pos hm hs y).le (pos hn ht y).le))
  unfold joint at hj
  filter_upwards [hj.prod_left_ae] with y hy
  have hd := (change_estimator hm hs hy (mean μ S)).2
  have he := loss_nonneg μ S (mean μ S) y
  have hp := pos hm hs y
  have hq := pos hn ht y
  have hu : den μ S y*den ν T y/(den μ S y + den ν T y) ≤ den μ S y := by
    rw [div_le_iff₀ (add_pos hp hq)]
    nlinarith [sq_nonneg (den μ S y)]
  change charge μ ν S T y ≤ _
  unfold charge
  apply le_trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  unfold T
  rw [const_mean hn]
  linarith only [hd,he]

omit [IsFiniteMeasure μ] in
lemma Optimal.control (ho : Optimal μ a S g) (ha : 0 < a) : Integrable (move a S) μ := by
  have hs := ho.sender
  apply ho.finite.mono_nonneg (by fun_prop)
    (Filter.Eventually.of_forall fun x => mul_nonneg ha.le (sq_nonneg _))
  exact Filter.Eventually.of_forall fun _ => le_add_of_nonneg_right (risk_nonneg _ _)

lemma Optimal.second (ho : Optimal μ a S g) (ha : 0 < a)
    (hx : Integrable (fun x => x^2) μ) (d : ℝ) :
    Integrable (fun x => (d-S x)^2) μ := by
  have hs := ho.sender
  have hI : Integrable (fun x => (S x-x)^2) μ := by
    apply ((ho.control ha).const_mul a⁻¹).congr
    exact Filter.Eventually.of_forall fun x => by unfold move; field_simp
  have hbase := (hx.add hI).const_mul (4:ℝ)
  have hd : Integrable (fun _ : ℝ => 2*d^2) μ := integrable_const _
  apply (hbase.add hd).mono' (by fun_prop)
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply,Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (d+S x),sq_nonneg (S x-2*x)]

end AppendixD.HalfLine
