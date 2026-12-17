import MContinueBase
import MLocalReceiver
noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD AppendixF MainPaper.Ordered
set_option maxHeartbeats 1400000

def one (g : ℝ → ℝ) (t y : ℝ) := phi (y-t) * (g y-t)^2
def e (g : ℝ → ℝ) (t : ℝ) := ∫⁻ y, ENNReal.ofReal (one g t y)
def excess (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) := Mix.p μ y * (g y - Mix.g μ y)^2
def budget (μ : Measure ℝ) (g : ℝ → ℝ) := ∫⁻ y, ENNReal.ofReal (excess μ g y)

variable {μ : Measure ℝ} {g : ℝ → ℝ} {t : ℝ}

theorem one_pos (g : ℝ → ℝ) (t y : ℝ) : 0 ≤ one g t y :=
  mul_nonneg (phi_pos _).le (sq_nonneg _)

theorem one_square (g : ℝ → ℝ) (t : ℝ) :
    one g t = fun y => Overlap.square id g (t,y) := by
  funext y
  simp only [one,Overlap.square,Bayes.lk,id_eq,mul_comm]

theorem one_integral (g : ℝ → ℝ) (t : ℝ) : (∫ y, one g t y) = risk g t := by
  rw [one_square]
  exact Overlap.square_average id g t

theorem one_meas (hg : Measurable g) (t : ℝ) : Measurable (one g t) := by
  rw [one_square]
  exact (Overlap.square_meas measurable_id hg).comp (measurable_const.prodMk measurable_id)

theorem e_real (hi : Integrable (one g t)) : e g t = ENNReal.ofReal (risk g t) := by
  rw [e,←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (one_pos g t)), one_integral]

theorem one_int (hg : Measurable g) (ht : e g t ≠ ⊤) : Integrable (one g t) :=
  ⟨(one_meas hg t).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (one_pos g t))).mpr (lt_top_iff_ne_top.mpr ht)⟩

theorem p_pos (μ : Measure ℝ) (y : ℝ) : 0 ≤ Mix.p μ y :=
  integral_nonneg fun x => (Bayes.lk_pos id y x).le

theorem plus_pos (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) : 0 ≤ plus μ g y :=
  mul_nonneg (p_pos _ _) (sq_nonneg _)

theorem minus_pos (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) : 0 ≤ minus μ g y :=
  mul_nonneg (p_pos _ _) (sq_nonneg _)

theorem excess_pos (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) : 0 ≤ excess μ g y :=
  mul_nonneg (p_pos _ _) (sq_nonneg _)

theorem split (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) :
    excess μ g y = plus μ g y + minus μ g y := by
  unfold excess plus minus
  rcases le_total (g y) (Mix.g μ y) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

variable [IsFiniteMeasure μ]

theorem excess_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Measurable g) :
    Measurable (excess μ g) :=
  (p_meas μ).mul ((hg.sub (g_meas μ)).pow_const 2)

theorem plus_int (hg : Measurable g) (hi : Integrable (excess μ g)) :
    Integrable (plus μ g) := by
  have hm : Measurable (plus μ g) :=
    (p_meas μ).mul (((hg.sub (g_meas μ)).max measurable_const).pow_const 2)
  refine hi.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ (plus_pos μ g))
    (ae_of_all _ fun y => ?_)
  rw [split]
  exact le_add_of_nonneg_right (minus_pos _ _ _)

theorem retained (hp : μ ≠ 0) (h₂ : Integrable (fun x => x^2) μ)
    (hg : Measurable g) (hj : Overlap.joint μ id g) :
    Integrable (plus μ g) ∧ Integrable (minus μ g) ∧
    (∫ s, risk g s ∂μ) = GaRisk μ + Rplus μ g + Rminus μ g := by
  obtain ⟨_,_,hi,he⟩ := MainPaper.Local.receiver_split hp h₂ hj
  change Integrable (excess μ g) at hi
  have h₁ := plus_int hg hi
  have h₃ : Integrable (minus μ g) := (hi.sub h₁).congr (ae_of_all _ fun y => by
    rw [Pi.sub_apply,split,add_sub_cancel_left])
  refine ⟨h₁,h₃,?_⟩
  change _ = GaRisk μ + ∫ y, excess μ g y at he
  simp_rw [split] at he
  rw [integral_add h₁ h₃,←add_assoc] at he
  exact he

end MainPaper.Continue
