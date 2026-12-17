import DIntervention
noncomputable section
namespace AppendixD.HalfLine
open MeasureTheory Set AppendixA Bayes Overlap
set_option maxHeartbeats 1700000
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {S T g H : ℝ → ℝ} {a t : ℝ}

theorem Optimal.partial (ho : Optimal μ a S g)
    (ht : Measurable T) (hh : Measurable H)
    (hl : joint (left μ t) S H) (hr : joint (right μ t) T H)
    (hi : Integrable (move a S) (left μ t))
    (hj : Integrable (move a T) (right μ t)) :
    (∫ x, cost a g x (S x) ∂μ) ≤
      (∫ x, cost a H x (S x) ∂left μ t) + ∫ x, cost a H x (T x) ∂right μ t := by
  let W := (Iio t).piecewise S T
  have hw : Measurable W := ho.sender.piecewise measurableSet_Iio ht
  have he : ∀ᵐ x ∂left μ t, W x = S x :=
    (ae_restrict_mem measurableSet_Iio).mono fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hf : ∀ᵐ x ∂right μ t, W x = T x :=
    (ae_restrict_mem measurableSet_Ici).mono fun x hx =>
      piecewise_eq_of_notMem _ _ _ (show x ∉ Iio t from not_lt_of_ge (show t ≤ x from hx))
  have h₁ : (fun x => cost a H x (W x)) =ᵐ[left μ t] (fun x => cost a H x (S x)) :=
    he.mono fun x hx => congrArg (cost a H x) hx
  have h₂ : (fun x => cost a H x (W x)) =ᵐ[right μ t] (fun x => cost a H x (T x)) :=
    hf.mono fun x hx => congrArg (cost a H x) hx
  have h₃ : ∀ᵐ x ∂μ, Integrable (riskAt H (W x)) volume := by
    rw [← cut μ t,ae_add_measure_iff]
    constructor
    · filter_upwards [he,hl.section'] with x hx hx' using hx.symm ▸ hx'
    filter_upwards [hf,hr.section'] with x hx hx' using hx.symm ▸ hx'
  have h₄ : Integrable (fun x => cost a H x (W x)) (left μ t) :=
    (hi.add hl.risk_int).congr h₁.symm
  have h₅ : Integrable (fun x => cost a H x (W x)) (right μ t) :=
    (hj.add hr.risk_int).congr h₂.symm
  have h₆ : Integrable (fun x => cost a H x (W x)) μ := by
    rw [← cut μ t,integrable_add_measure]
    exact ⟨h₄,h₅⟩
  refine (ho.compare W H hw hh h₃ h₆).trans_eq ?_
  conv_lhs => rw [← cut μ t,integral_add_measure h₄ h₅,integral_congr_ae h₁,integral_congr_ae h₂]


lemma shift (hx : Integrable (fun x => x^2) μ) (d : ℝ) :
    Integrable (fun x => (d-x)^2) μ := by
  apply ((integrable_const (2*d^2)).add (hx.const_mul 2)).mono' (by fun_prop)
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply,Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (x+d)]

theorem Optimal.intervene (ho : Optimal μ a S g) (ha : 0 < a)
    (hx : Integrable (fun x => x^2) μ) (d : ℝ) (hp : 0 < right μ t univ) :
    (∫ x, cost a g x (S x) ∂right μ t) - (∫ x, a*(d-x)^2 ∂right μ t) ≤
      penalty (left μ t) (right μ t) S (fun _ => d) := by
  have hl : joint (left μ t) S g := by
    apply joint_of ho.sender ho.receiver (ae_restrict_of_ae ho.section_int)
    apply (ho.finite.sub (ho.control ha)).restrict.congr
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [Pi.sub_apply,cost,move]
    ring
  have hr : joint (right μ t) (fun _ => d) (fun _ => d) := by unfold joint square; simp
  have hpool : ∃ H, Measurable H ∧ joint (left μ t) S H ∧ joint (right μ t) (fun _ => d) H ∧
      (∫ x, risk H (S x) ∂left μ t) + (∫ _x, risk H d ∂right μ t) ≤
        (∫ x, risk g (S x) ∂left μ t) + penalty (left μ t) (right μ t) S (fun _ => d) := by
    by_cases hm : left μ t = 0
    · refine ⟨fun _ => d,measurable_const,?_,hr,?_⟩
      · simp [hm,joint]
      · simp [hm,constant_risk,penalty,charge,den]
    have hlp := Measure.measure_univ_pos.mpr hm
    have hc := penalty_integrable hlp hp ho.sender d (ho.second ha hx d).restrict
    obtain ⟨H,hh,hi,hj,hcmp⟩ := refit hlp hp ho.sender measurable_const hl hr hc
    exact ⟨H,hh,hi,hj,by simpa only [constant_risk,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,integral_zero,add_zero] using hcmp⟩
  obtain ⟨H,hh,hi,hj,hcmp⟩ := hpool
  have hm : Integrable (move a S) (left μ t) := (ho.control ha).restrict
  have hn : Integrable (move a (fun _ => d)) (right μ t) := ((shift hx d).const_mul a).restrict
  have h₁ := ho.partial measurable_const hh hi hj hm hn
  have hcost : (∫ x, cost a g x (S x) ∂μ) =
      (∫ x, cost a g x (S x) ∂left μ t) + ∫ x, cost a g x (S x) ∂right μ t := by
    conv_lhs => rw [← cut μ t,integral_add_measure ho.finite.restrict ho.finite.restrict]
  rw [hcost] at h₁
  unfold cost at *
  unfold move at hm hn
  rw [integral_add hm hl.risk_int,integral_add hm hi.risk_int,integral_add hn hj.risk_int] at h₁
  linarith only [hcmp,h₁]

lemma transfer {w x s : ℝ} (ha : 0 < a) (ht : t ≤ x)
    (h : a*w^2 ≤ cost a g t s) :
    a*(max (w-(x-t)) 0)^2 ≤ cost a g x s := by
  unfold cost at *
  rcases le_total (w-(x-t)) 0 with hu|hu
  · rw [max_eq_right hu]
    linarith only [risk_nonneg g s,mul_nonneg ha.le (sq_nonneg (s-x))]
  rw [max_eq_left hu]
  rcases le_total s (t+w) with hs|hs
  · linarith only [h,mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs))]
  linarith only [risk_nonneg g s,mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hs)
    (by linarith : 0 ≤ s-x+(t+w-x)))]

/-- The conditional excess is x−t under the normalized right restriction.
The penalty uses the unnormalized measures, including a possible empty prefix. -/
theorem half_line (ho : Optimal μ a S g) (ha : 0 < a)
    (hx : Integrable (fun x => x^2) μ) {w : ℝ} (hp : μ (Ici t) ≠ 0)
    (h : ∀ s, a*w^2 ≤ cost a g t s) (b : ℝ) :
    a * μ.real (Ici t) *
      (∫ x, (max (w-(x-t)) 0)^2 - (b-(x-t))^2 ∂ProbabilityTheory.cond μ (Ici t)) ≤
      penalty (left μ t) (right μ t) S (fun _ => t+b) := by
  have hn : 0 < right μ t univ := by
    rw [right,Measure.restrict_apply_univ]
    exact pos_iff_ne_zero.mpr hp
  let f := fun x => (max (w-(x-t)) 0)^2
  have hf : Integrable f (right μ t) := by
    apply (shift hx (t+w)).restrict.mono' (by unfold f; fun_prop)
    refine Filter.Eventually.of_forall fun x => ?_
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (w-(x-t)) 0 with hh|hh
    · rw [max_eq_right hh]; nlinarith [sq_nonneg (t+w-x)]
    · rw [max_eq_left hh]; exact le_of_eq (by ring)
  have hv := ho.intervene ha hx (t+b) hn
  have hl : (∫ x, a * f x ∂right μ t) ≤ ∫ x, cost a g x (S x) ∂right μ t :=
    integral_mono_ae (hf.const_mul a) ho.finite.restrict
      ((ae_restrict_mem measurableSet_Ici).mono fun x ht => transfer ha ht (h (S x)))
  have hb := (shift hx (t+b)).restrict (s:=Ici t)
  rw [integral_const_mul] at hl hv
  have he : (fun x => (max (w-(x-t)) 0)^2 - (b-(x-t))^2) = fun x => f x - (t+b-x)^2 := by
    ext x; unfold f; ring
  have hpos : μ.real (Ici t) ≠ 0 := (ENNReal.toReal_pos hp (measure_ne_top _ _)).ne'
  rw [he,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    integral_sub hf hb,← measureReal_def,← mul_assoc, mul_assoc a, mul_inv_cancel₀ hpos,mul_one]
  linarith only [hl,hv]
end AppendixD.HalfLine
