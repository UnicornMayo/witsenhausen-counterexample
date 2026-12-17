import DRefit
import DOptimal
import DForceCost

/-! Replacing a sender policy on a half-line. The estimator is refitted
to both groups, and the comparison follows from global optimality. -/
noncomputable section
namespace AppendixD.Force
open AppendixA Bayes Overlap MeasureTheory Set
set_option maxHeartbeats 1300000

def movementCost (S : ℝ → ℝ) (t : ℝ) := (1/25)*(S t-t)^2

theorem cut (t : ℝ) : left t + right t = source := by
  simpa only [compl_Iio] using Measure.restrict_add_restrict_compl
    (μ:=source) (s:=Iio t) measurableSet_Iio

variable {S T g H : ℝ → ℝ} {t : ℝ}

theorem Optimal.partial (ho : Optimal S g) (hs : Measurable S)
    (ht : Measurable T) (hh : Measurable H)
    (hl : joint (left t) S H) (hr : joint (right t) T H)
    (hi : Integrable (movementCost S) (left t))
    (hj : Integrable (movementCost T) (right t)) :
    (∫ x, cost g x (S x) ∂source) ≤
      (∫ x, cost H x (S x) ∂left t) + ∫ x, cost H x (T x) ∂right t := by
  let W := (Iio t).piecewise S T
  have hw : Measurable W := hs.piecewise measurableSet_Iio ht
  have he : ∀ᵐ x ∂left t, W x = S x :=
    (ae_restrict_mem measurableSet_Iio).mono fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hf : ∀ᵐ x ∂right t, W x = T x :=
    (ae_restrict_mem measurableSet_Ici).mono fun x hx =>
      piecewise_eq_of_notMem _ _ _ (show x ∉ Iio t from not_lt_of_ge (show t ≤ x from hx))
  have h₁ : (fun x => cost H x (W x)) =ᵐ[left t] (fun x => cost H x (S x)) :=
    he.mono fun x hx => congrArg (cost H x) hx
  have h₂ : (fun x => cost H x (W x)) =ᵐ[right t] (fun x => cost H x (T x)) :=
    hf.mono fun x hx => congrArg (cost H x) hx
  have h₃ : ∀ᵐ x ∂source, Integrable (riskAt H (W x)) volume := by
    rw [← cut t,ae_add_measure_iff]
    constructor
    · filter_upwards [he,hl.section'] with x hx hx' using hx.symm ▸ hx'
    filter_upwards [hf,hr.section'] with x hx hx' using hx.symm ▸ hx'
  have h₄ : Integrable (fun x => cost H x (W x)) (left t) :=
    (hi.add hl.risk_int).congr h₁.symm
  have h₅ : Integrable (fun x => cost H x (W x)) (right t) :=
    (hj.add hr.risk_int).congr h₂.symm
  have h₆ : Integrable (fun x => cost H x (W x)) source := by
    rw [← cut t,integrable_add_measure]
    exact ⟨h₄,h₅⟩
  refine (ho.compare W H hw hh h₃ h₆).trans_eq ?_
  rw [← cut t,integral_add_measure h₄ h₅,integral_congr_ae h₁,integral_congr_ae h₂]

theorem Optimal.control_int (ho : Optimal S g) (hs : Measurable S) :
    Integrable (movementCost S) source := by
  apply ho.finite.mono_nonneg (by fun_prop)
    (Filter.Eventually.of_forall fun x => mul_nonneg (by norm_num) (sq_nonneg _))
  exact Filter.Eventually.of_forall fun _ => le_add_of_nonneg_right (risk_nonneg _ _)

theorem Optimal.prefix_joint (ho : Optimal S g) (hs : Measurable S) (hg : Estimator g) (t : ℝ) :
    joint (left t) S g := by
  apply joint_of hs hg.measurable (Filter.Eventually.of_forall fun _ => hg.int_risk _)
  apply (ho.finite.sub (ho.control_int hs)).restrict.congr
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [Pi.sub_apply,cost,movementCost]
  ring

theorem constant_joint (d t : ℝ) : joint (right t) (fun _ => d) (fun _ => d) := by
  unfold joint square
  simp

theorem Optimal.intervene (ho : Optimal S g) (hs : Measurable S) (hg : Estimator g)
    (t d : ℝ) (hp : 0 < right t univ)
    (hc : Integrable (Overlap.charge (left t) (right t) S (fun _ => d)) volume) :
    (∫ x, cost g x (S x) ∂right t) - (∫ x, (1/25)*(d-x)^2 ∂right t) ≤
      penalty (left t) (right t) S (fun _ => d) := by
  have hl := ho.prefix_joint hs hg t
  have hr := constant_joint d t
  obtain ⟨H,hh,hi,hj,hcmp⟩ := refit (left_pos t) hp hs measurable_const hl hr hc
  have hm : Integrable (movementCost S) (left t) := (ho.control_int hs).restrict
  have hn : Integrable (movementCost (fun _ => d)) (right t) := by
    apply (((shift_int d).const_mul (1/25)).restrict).congr
    refine Filter.Eventually.of_forall fun x => ?_
    unfold movementCost
    ring
  have h₁ := ho.partial hs measurable_const hh hi hj hm hn
  have hcost : (∫ x, cost g x (S x) ∂source) =
      (∫ x, cost g x (S x) ∂left t) + ∫ x, cost g x (S x) ∂right t := by
    rw [← cut t,integral_add_measure ho.finite.restrict ho.finite.restrict]
  have hz : risk (fun _ => d) d = 0 := by simp [risk,riskAt,err]
  rw [hz] at hcmp
  simp only [integral_zero,add_zero] at hcmp
  rw [hcost] at h₁
  unfold cost at *
  unfold movementCost at hm hn
  rw [integral_add hm hl.risk_int,integral_add hm hi.risk_int,integral_add hn hj.risk_int] at h₁
  linarith only [hcmp,h₁]

#print axioms Optimal.intervene
end AppendixD.Force
