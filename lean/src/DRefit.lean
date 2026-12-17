import DRefitPoint

/-! The two restricted groups have a common measurable receiver with
expected risk at most the two original risks plus the overlap penalty.
Finite joint loss and all Fubini hypotheses are proved explicitly. -/
noncomputable section
namespace AppendixD.Overlap
open AppendixA Bayes MeasureTheory Real Set
set_option maxHeartbeats 1500000

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {S T g h : ℝ → ℝ}

theorem square_section (S g : ℝ → ℝ) (x z : ℝ) :
    square S g (x,z) = riskAt g (S x) (z-S x) := by
  simp only [square,riskAt,err,lk,add_sub_cancel]

theorem square_average (S g : ℝ → ℝ) (x : ℝ) :
    (∫ z, square S g (x,z)) = risk g (S x) := by
  simp_rw [square_section,integral_sub_right_eq_self]
  rfl

theorem square_norm (S g : ℝ → ℝ) (p : ℝ × ℝ) :
    ‖square S g p‖ = square S g p := Real.norm_of_nonneg (square_nonneg _ _ _)

omit [IsFiniteMeasure μ] in
theorem joint_of (hs : Measurable S) (hg : Measurable g)
    (hr : ∀ᵐ x ∂μ, Integrable (riskAt g (S x)) volume)
    (hi : Integrable (fun x => risk g (S x)) μ) : joint μ S g := by
  rw [joint,integrable_prod_iff (square_meas hs hg).aestronglyMeasurable]
  constructor
  · refine hr.mono fun x hx => ?_
    simp_rw [square_section]
    exact hx.comp_sub_right _
  simp_rw [square_norm,square_average]
  exact hi

theorem joint.section' (h : joint μ S g) :
    ∀ᵐ x ∂μ, Integrable (riskAt g (S x)) volume := by
  unfold joint at h
  refine h.prod_right_ae.mono fun x hx => ?_
  have he := hx.comp_add_left (S x)
  simpa only [square_section,add_sub_cancel_left] using he

omit [IsFiniteMeasure μ] in
theorem joint.risk_int (h : joint μ S g) :
    Integrable (fun x => risk g (S x)) μ := by
  unfold joint at h
  simpa only [square_average] using h.integral_prod_left

theorem joint.fubini (h : joint μ S g) :
    (∫ x, risk g (S x) ∂μ) = ∫ y, loss μ S g y := by
  unfold joint at h
  unfold loss
  rw [← integral_prod_symm _ h,integral_prod _ h]
  simp_rw [square_average]

theorem joint_of_observation (hs : Measurable S) (hg : Measurable g)
    (hr : ∀ᵐ y ∂volume, Integrable (fun x => square S g (x,y)) μ)
    (hi : Integrable (loss μ S g) volume) : joint μ S g := by
  rw [joint,integrable_prod_iff' (square_meas hs hg).aestronglyMeasurable]
  refine ⟨hr,?_⟩
  simp_rw [square_norm]
  exact hi

theorem refit (hm : 0 < μ univ) (hn : 0 < ν univ)
    (hs : Measurable S) (ht : Measurable T)
    (hi : joint μ S g) (hj : joint ν T h)
    (hc : Integrable (charge μ ν S T) volume) :
    ∃ H, Measurable H ∧ joint μ S H ∧ joint ν T H ∧
      (∫ x, risk H (S x) ∂μ) + (∫ x, risk H (T x) ∂ν) ≤
        (∫ x, risk g (S x) ∂μ) + (∫ x, risk h (T x) ∂ν) + penalty μ ν S T := by
  let H := pooled μ ν S T
  have hH : Measurable H := pool_meas hm hn hs ht
  have hh : ∀ᵐ y ∂volume, Integrable (fun x => square S H (x,y)) μ ∧
      Integrable (fun x => square T H (x,y)) ν ∧
      loss μ S H y + loss ν T H y ≤ loss μ S g y + loss ν T h y + charge μ ν S T y := by
    unfold joint at hi hj
    filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with y hy hy' using
      point_compare hm hn hs ht hy hy'
  have h₁ : Integrable (loss μ S g) volume := Integrable.integral_prod_right hi
  have h₂ : Integrable (loss ν T h) volume := Integrable.integral_prod_right hj
  have h₃ := (h₁.add h₂).add hc
  have hL : Integrable (loss μ S H) volume := by
    apply h₃.mono_nonneg (loss_meas μ hs hH).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => loss_nonneg _ _ _ _)
    exact hh.mono fun _ he => (le_add_of_nonneg_right (loss_nonneg _ _ _ _)).trans he.2.2
  have hR : Integrable (loss ν T H) volume := by
    apply h₃.mono_nonneg (loss_meas ν ht hH).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => loss_nonneg _ _ _ _)
    exact hh.mono fun _ he => (le_add_of_nonneg_left (loss_nonneg _ _ _ _)).trans he.2.2
  have h₄ := joint_of_observation hs hH (hh.mono fun _ he => he.1) hL
  have h₅ := joint_of_observation ht hH (hh.mono fun _ he => he.2.1) hR
  refine ⟨H,hH,h₄,h₅,?_⟩
  rw [hi.fubini,hj.fubini,h₄.fubini,h₅.fubini,penalty,
    ← integral_add' hL hR,← integral_add' h₁ h₂,← integral_add' (h₁.add h₂) hc]
  exact integral_mono_ae (hL.add hR) h₃ (hh.mono fun _ he => he.2.2)

#print axioms refit
end AppendixD.Overlap
