import MRegretBase

/-! A joint, possibly randomized, policy can be compared to every
pointwise minimizing sender policy with the same initial state law.
The expected pointwise excess equals the full change in cost at a
fixed estimator. No sender optimality assumption is used. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD
set_option maxHeartbeats 1500000

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {g S : ℝ → ℝ}

theorem joint_evaluate (hg : Estimator g) (hf : jointJ P g < ⊤) :
    Integrable (fun p : ℝ × ℝ => AppendixA.cost g p.1 p.2) P ∧
    jointJ P g = ENNReal.ofReal (∫ p : ℝ × ℝ, AppendixA.cost g p.1 p.2 ∂P) := by
  have hm := hg.measurable
  have hm' : Measurable (raw g) := by unfold raw; fun_prop
  have hn (p) : 0 ≤ raw g p := by unfold raw; positivity
  have hi : Integrable (raw g) (P.prod Bayes.noise) :=
    ⟨hm'.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr hf⟩
  have he : (fun p => ∫ z, raw g (p,z) ∂Bayes.noise) =
      fun p : ℝ × ℝ => AppendixA.cost g p.1 p.2 := funext fun p => noise_cost hg p.1 p.2
  refine ⟨hi.integral_prod_left.congr (Filter.Eventually.of_forall (congrFun he)),?_⟩
  rw [jointJ,← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    integral_prod _ hi,he]

theorem response_cost (hx : P.map Prod.fst = Bayes.source)
    (hg : Estimator g) (hf : jointJ P g < ⊤) (hs : ∀ x, Minimum g x (S x)) :
    Measurable S ∧ J S g ≤ jointJ P g ∧
    Integrable (fun p : ℝ × ℝ => cost (1/25) (risk g) p.1 p.2 -
      cost (1/25) (risk g) p.1 (S p.1)) P ∧
    (∫ p : ℝ × ℝ, cost (1/25) (risk g) p.1 p.2 - cost (1/25) (risk g) p.1 (S p.1) ∂P) =
      (jointJ P g).toReal - (J S g).toReal := by
  have hc (x v : ℝ) : cost (1/25) (risk g) x v = AppendixA.cost g x v := by
    unfold cost AppendixA.cost
    ring
  simp_rw [hc]
  obtain ⟨hi,hj⟩ := joint_evaluate hg hf
  have hmono : StrictMono S := fun _ _ h => action_order hg (hs _) (hs _) h
  have hm := hmono.monotone.measurable
  have hv : (fun x => AppendixA.cost g x (S x)) = H g :=
    funext fun x => (value_eq (hs x)).symm
  have hn (x s : ℝ) : 0 ≤ AppendixA.cost g x s :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (risk_nonneg _ _)
  have hme : Measurable (fun x => AppendixA.cost g x (S x)) := hv.symm ▸ (value_continuous hg).measurable
  have hl (p : ℝ × ℝ) : AppendixA.cost g p.1 (S p.1) ≤ AppendixA.cost g p.1 p.2 :=
    hs p.1 p.2
  have hk : Integrable (fun p : ℝ × ℝ => AppendixA.cost g p.1 (S p.1)) P :=
    hi.mono_nonneg (hme.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hn _ _) (Filter.Eventually.of_forall hl)
  have ht : Integrable (fun x => AppendixA.cost g x (S x)) Bayes.source := by
    rw [← hx,integrable_map_measure hme.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hk
  have he : J S g = ENNReal.ofReal (∫ p : ℝ × ℝ, AppendixA.cost g p.1 (S p.1) ∂P) := by
    rw [evaluate hm hg.measurable (Filter.Eventually.of_forall fun _ => hg.int_risk _) ht,
      ← hx,integral_map measurable_fst.aemeasurable hme.aestronglyMeasurable]
  rw [hj,he]
  refine ⟨hm,ENNReal.ofReal_le_ofReal (integral_mono hk hi hl),hi.sub hk,?_⟩
  rw [integral_sub hi hk,ENNReal.toReal_ofReal (integral_nonneg fun _ => hn _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => hn _ _)]

#print axioms joint_evaluate
#print axioms response_cost
end MainPaper.Cross
