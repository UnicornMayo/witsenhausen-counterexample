import MRegretRefitLaw

/-! Exact refitting gain for an arbitrary joint initial state and action.
The decomposition first holds in the extended nonnegative reals. Finite
original cost gives integrability of the gain and permits real subtraction. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory AppendixD AppendixD.Bayes AppendixABCD
set_option maxHeartbeats 1800000

theorem joint_refit_extended (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : Measurable g) :
    jointJ P g = jointJ P (jointReceiver P) +
      ∫⁻ y, ENNReal.ofReal (den (P.map Prod.snd) id y * (g y - jointReceiver P y)^2) := by
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hr : Measurable (jointReceiver P) :=
    (fitted (P.map Prod.snd) measurable_id).regular.measurable
  have hm := Overlap.loss_meas (P.map Prod.snd) measurable_id hr
  rw [joint_objective P hg,joint_objective P hr,add_assoc,← lintegral_add_left hm.ennreal_ofReal]
  congr 1
  apply lintegral_congr
  intro y
  rw [posterior_square (P.map Prod.snd) g y,ENNReal.ofReal_add
    (Overlap.loss_nonneg _ _ _ _) (mul_nonneg (den_pos measurable_id _).le (sq_nonneg _))]
  rfl

theorem joint_refit (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : Measurable g) (hf : jointJ P g < ⊤) :
    jointJ P (jointReceiver P) ≤ jointJ P g ∧
    Integrable (fun y => Bayes.den (P.map Prod.snd) id y * (g y - jointReceiver P y)^2) volume ∧
    (jointJ P g).toReal = (jointJ P (jointReceiver P)).toReal +
      ∫ y, Bayes.den (P.map Prod.snd) id y * (g y - jointReceiver P y)^2 := by
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hr : Measurable (jointReceiver P) :=
    (fitted (P.map Prod.snd) measurable_id).regular.measurable
  let e := fun y => den (P.map Prod.snd) id y * (g y - jointReceiver P y)^2
  have hm : Measurable e :=
    (Overlap.den_meas (μ:=P.map Prod.snd) (by simp) measurable_id).mul ((hg.sub hr).pow_const 2)
  have hn (y : ℝ) : 0 ≤ e y :=
    mul_nonneg (den_pos measurable_id _).le (sq_nonneg _)
  have he := joint_refit_extended P hg
  have h₁ : jointJ P (jointReceiver P) ≤ jointJ P g :=
    he.symm ▸ le_add_of_nonneg_right bot_le
  have h₂ : (∫⁻ y, ENNReal.ofReal (e y)) < ⊤ := by
    rw [he] at hf
    exact lt_of_le_of_lt (le_add_of_nonneg_left bot_le) hf
  have hi : Integrable e volume :=
    ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr h₂⟩
  refine ⟨h₁,hi,?_⟩
  rw [he,ENNReal.toReal_add (h₁.trans_lt hf).ne h₂.ne,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

#print axioms joint_refit_extended
#print axioms joint_refit
end MainPaper.Cross
