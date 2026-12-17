import DSlopeLaw

/-! Gaussian densities of arbitrary finite restrictions satisfy the score identity.
No moment of the sender is needed, since a derivative of the kernel is bounded. -/
noncomputable section
namespace AppendixD.Overlap
open MeasureTheory Real Set AppendixA Bayes
set_option maxHeartbeats 900000

def mean (μ : Measure ℝ) (S : ℝ → ℝ) (y : ℝ) :=
  (∫ x, S x * lk S y x ∂μ) / den μ S y

theorem score_bound (u : ℝ) : |u| * phi u ≤ 1 / √(2*π) := by
  unfold phi
  rw [← mul_div_assoc,neg_div,exp_neg,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [div_le_one (exp_pos _)]
  nlinarith [add_one_le_exp (u^2/2),sq_nonneg (|u|-1),sq_abs u]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}

theorem pos (hm : 0 < μ univ) (hs : Measurable S) (y : ℝ) : 0 < den μ S y := by
  rw [den,integral_pos_iff_support_of_nonneg (fun x => (lk_pos S y x).le) (lk_int hs y),
    Function.support_eq_univ (fun x => (lk_pos S y x).ne')]
  exact hm

theorem score_aux (hs : Measurable S) (y : ℝ) :
    Integrable (fun x => (S x-y)*lk S y x) μ ∧
    HasDerivAt (den μ S) (∫ x, (S x-y)*lk S y x ∂μ) y := by
  let d (z x : ℝ) := (S x-z)*lk S z x
  have hd (z x : ℝ) : HasDerivAt (fun w => lk S w x) (d z x) z := by
    have h := (Free.dphi (z-S x)).comp z ((hasDerivAt_id' z).sub_const (S x))
    convert h using 1 <;> try rfl
    dsimp [d,lk]
    ring
  have hb (x z : ℝ) : ‖d z x‖ ≤ 1 / √(2*π) := by
    unfold d
    rw [norm_mul,Real.norm_eq_abs,abs_sub_comm,Real.norm_of_nonneg (lk_pos _ _ _).le]
    exact score_bound _
  have hd' : Measurable (d y) := (hs.sub_const y).mul (lk_meas hs y)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=lk S) (F':=d)
    (Metric.ball_mem_nhds y zero_lt_one)
    (.of_forall fun z => (lk_meas hs z).aestronglyMeasurable)
    (lk_int hs y) hd'.aestronglyMeasurable
    (.of_forall fun x z _ => hb x z) (integrable_const _)
    (.of_forall fun x z _ => hd z x)

theorem first_int (hs : Measurable S) (y : ℝ) :
    Integrable (fun x => S x * lk S y x) μ := by
  apply (((score_aux (μ:=μ) hs y).1).add ((lk_int hs y).const_mul y)).congr
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [Pi.add_apply]
  ring

theorem mean_mul (hm : 0 < μ univ) (hs : Measurable S) (y : ℝ) :
    mean μ S y * den μ S y = ∫ x, S x * lk S y x ∂μ :=
  div_mul_cancel₀ _ (pos hm hs y).ne'

theorem score (hm : 0 < μ univ) (hs : Measurable S) (y : ℝ) :
    HasDerivAt (den μ S) ((mean μ S y-y)*den μ S y) y := by
  rw [sub_mul,mean_mul hm hs,den,← integral_const_mul,
    ← integral_sub (first_int hs y) ((lk_int hs y).const_mul y)]
  simp_rw [← sub_mul]
  exact (score_aux hs y).2

theorem mean_le (hm : 0 < μ univ) (hs : Measurable S) {c : ℝ}
    (h : ∀ᵐ x ∂μ, S x ≤ c) (y : ℝ) : mean μ S y ≤ c := by
  rw [← mul_le_mul_iff_left₀ (pos hm hs y),mean_mul hm hs,den,← integral_const_mul]
  exact integral_mono_ae (first_int hs y) ((lk_int hs y).const_mul c)
    (h.mono fun x hx => mul_le_mul_of_nonneg_right hx (lk_pos _ _ _).le)

theorem le_mean (hm : 0 < μ univ) (hs : Measurable S) {c : ℝ}
    (h : ∀ᵐ x ∂μ, c ≤ S x) (y : ℝ) : c ≤ mean μ S y := by
  rw [← mul_le_mul_iff_left₀ (pos hm hs y),mean_mul hm hs,den,← integral_const_mul]
  exact integral_mono_ae ((lk_int hs y).const_mul c) (first_int hs y)
    (h.mono fun x hx => mul_le_mul_of_nonneg_right hx (lk_pos _ _ _).le)

end AppendixD.Overlap
