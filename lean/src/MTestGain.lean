import MTestGainBase

/-! Gaussian tests. The gain formula holds in the extended nonnegative reals,
so no extra finiteness or positivity assumptions are needed on the coefficients. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA
open scoped ENNReal
set_option maxHeartbeats 1100000

variable {a b : ℝ → ℝ}

theorem measurable_gain (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun y => gain (a y) (b y)) := by
  simp_rw [← Trial.iSup_eq]
  apply Measurable.iSup
  intro n
  have hg := (Trial.estimate ha hb n).measurable
  unfold Trial.reduction
  exact (((measurable_const.mul hb).mul hg).sub (ha.mul (hg.pow_const 2))).ennreal_ofReal

/-- A finite number bounds every achievable gain exactly when it bounds
the integral of pointwise gains. Bounded measurable estimators suffice to test the bound. -/
theorem gain_iff (ha : Measurable a) (hb : Measurable b)
    (hi : ∀ g : ℝ → ℝ, Estimator g → Integrable (fun y => 2*b y*g y-a y*(g y)^2))
    (r : ℝ) :
    (∀ g : ℝ → ℝ, Estimator g → (∫ y, 2*b y*g y-a y*(g y)^2) ≤ r) ↔
    0 ≤ r ∧ (∫⁻ y, gain (a y) (b y)) ≤ ENNReal.ofReal r := by
  constructor
  · intro h
    have hz : Estimator (fun _ => 0) :=
      ⟨measurable_const,0,le_rfl,fun _ => by simp⟩
    refine ⟨by simpa using h _ hz,?_⟩
    let pick := fun (n : ℕ) (y : ℝ) => Trial.pick (a y) (b y) n
    let f := fun (n : ℕ) (y : ℝ) => Trial.reduction (a y) (b y) (pick n y)
    have hp (n) : Estimator (pick n) := Trial.estimate ha hb n
    have hf (n) : Integrable (f n) := hi _ (hp n)
    have hm : ∀ᵐ y ∂volume, Monotone (fun n => ENNReal.ofReal (f n y)) :=
      ae_of_all _ fun y _ _ hmn => ENNReal.ofReal_le_ofReal (Trial.mono (a y) (b y) hmn)
    simp_rw [← Trial.iSup_eq]
    rw [lintegral_iSup' (fun n => (hf n).aemeasurable.ennreal_ofReal) hm]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ fun _ => Trial.pos _ _ n)]
    exact ENNReal.ofReal_le_ofReal (h _ (hp n))
  · rintro ⟨hr,hu⟩ g hg
    let F := fun y => 2*b y*g y-a y*(g y)^2
    have hf : Integrable F := hi g hg
    have hm : Integrable (fun y => max (F y) 0) := hf.pos_part
    refine le_trans (integral_mono hf hm (fun y => le_max_left _ _)) ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hr,
      ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun _ => le_max_right _ _)]
    refine (lintegral_mono ?_).trans hu
    intro y
    rcases le_or_gt 0 (F y) with h|h
    · change ENNReal.ofReal (max (F y) 0) ≤ _
      rw [max_eq_left h]
      exact Trial.reduction_le _ _ _
    change ENNReal.ofReal (max (F y) 0) ≤ _
    rw [max_eq_right h.le,ENNReal.ofReal_zero]
    exact zero_le

#print axioms gain_iff
end MainPaper.Gaussian
