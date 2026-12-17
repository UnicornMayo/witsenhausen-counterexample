import DForceInterpolation
import DForceCost
import DOverlap

/-! Split the restricted sender law at the start of the branch. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real Bayes NormalTail AppendixA Overlap
set_option maxHeartbeats 1400000

def K := kappa (3/8) (1-3/8) 8.20 / (3/8)
def centered (y : ℝ) (S : ℝ → ℝ) (t : ℝ) := S t-y
def branchExp (y t : ℝ) := exp (0.64*max (t-y) 0)
def envelope (y t : ℝ) := exp (-22)+(Icc (y-4.35) (y+4.40)).indicator (branchExp y) t

theorem K_bounds : 0 < K ∧ 22 ≤ 4.75*K ∧ 0.133*K ≤ 0.64 := by
  norm_num [K,kappa]

theorem envelope_pos (y t : ℝ) : 0 < envelope y t := by
  unfold envelope
  exact add_pos_of_pos_of_nonneg (exp_pos _)
    (indicator_nonneg (fun _ _ => (exp_pos _).le) _)

theorem envelope_int (y : ℝ) : Integrable (envelope y) source := by
  have hi : IntegrableOn (branchExp y) (Icc (y-4.35) (y+4.40)) source := by
    apply Continuous.integrableOn_Icc
    unfold branchExp
    fun_prop
  exact (integrable_const _).add ((integrable_indicator_iff measurableSet_Icc).mpr hi)

theorem envelope_value (y : ℝ) :
    (∫ t, envelope y t ∂source) =
    (early y + ∫ h in Icc (-4.35) 4.40, ratio y h)*gamma (y+4.40) := by
  have hi : IntegrableOn (branchExp y) (Icc (y-4.35) (y+4.40)) source := by
    apply Continuous.integrableOn_Icc
    unfold branchExp
    fun_prop
  have hs : Icc (y-4.35) (y+4.40) = (fun z => y+z) '' Icc (-4.35) 4.40 := by
    ext t
    simp only [mem_Icc,mem_image]
    constructor
    · rintro ⟨ht,ht'⟩
      exact ⟨t-y,⟨by linarith,by linarith⟩,by ring⟩
    rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    constructor <;> linarith
  unfold envelope early
  rw [integral_add (integrable_const _) ((integrable_indicator_iff measurableSet_Icc).mpr hi),integral_const,
    probReal_univ,one_smul,integral_indicator measurableSet_Icc,gamma_int measurableSet_Icc,
    change_shift measurableSet_Icc y hs,add_mul,div_mul_cancel₀ _ (gamma_pos _).ne',
    ← integral_mul_const]
  simp only [branchExp,add_sub_cancel_left,ratio_branch]

variable {g S : ℝ → ℝ} {y a u v t : ℝ}

theorem Mix.envelope (h : Mix y u v) :
    (∫ t, Force.envelope y t ∂source) ≤ exp (logCap u v)*Q ((y+4.40)/5) := by
  rw [envelope_value]
  have hp : 0 ≤ Force.early y + ∫ h in Icc (-4.35) 4.40, Force.ratio y h :=
    add_nonneg (div_nonneg (exp_pos _).le (gamma_pos _).le)
      (integral_nonneg (fun _ => (exp_pos _).le))
  have hc := h.cap
  unfold T at hc
  linarith only [mul_le_mul_of_nonneg_left h.hazard hp,
    mul_le_mul_of_nonneg_right hc (Q_pos h.xpos).le]

structure Prefix (S g : ℝ → ℝ) (y a : ℝ) : Prop where
  est : Estimator g
  acc : Accurate g y
  best : ∀ x, Minimum g x (S x)
  start : y-a ≤ 4.35
  earlier : ∀ x, x < a → S x ≤ y-4.75
  short : ∀ x ∈ Ioo y (y+4.40), Short g y x (S x)

theorem Prefix.above (h : Prefix S g y a) (ht : t < y+4.40) :
    centered y S t ≤ 0.133*max (t-y) 0 := by
  rcases le_or_gt t y with hz|hz
  · unfold centered
    rw [max_eq_right (sub_nonpos.mpr hz)]
    linarith only [h.acc.ub h.est (h.best t) hz]
  have hh := (h.short t ⟨hz,ht⟩).shift
  rw [abs_of_pos (sub_pos.mpr hz)] at hh
  rw [max_eq_left (sub_nonneg.mpr hz.le)]
  exact (le_abs_self _).trans hh

theorem Prefix.ordered (h : Prefix S g y a) :
    ∀ᵐ t ∂left (y+4.40), centered y S t ≤ 8.20 := by
  refine (ae_restrict_mem measurableSet_Iio).mono fun t ht => ?_
  apply (h.above ht).trans
  change t < y+4.40 at ht
  have hx : max (t-y) 0 ≤ 4.40 := max_le (by linarith) (by norm_num)
  linarith

theorem Prefix.dom (h : Prefix S g y a) (ht : t < y+4.40) :
    exp (K*(centered y S t-0)) ≤ envelope y t := by
  unfold envelope
  by_cases hz : t < y-4.35
  · have he := h.earlier t (by linarith only [h.start,hz])
    apply le_add_of_le_of_nonneg _
      (indicator_nonneg (fun _ _ => (exp_pos _).le) _)
    rw [exp_le_exp,centered]
    linarith only [K_bounds.2.1,mul_le_mul_of_nonneg_left he K_bounds.1.le]
  rw [indicator_of_mem (show t ∈ Icc (y-4.35) (y+4.40) from ⟨le_of_not_gt hz,ht.le⟩)]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [branchExp,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (h.above ht) K_bounds.1.le,
    mul_le_mul_of_nonneg_right K_bounds.2.2 (le_max_right (t-y) 0)]

theorem Prefix.control (h : Prefix S g y a) (hs : Measurable S) (hm : Mix y u v) :
    Integrable (fun t => exp (K*(centered y S t-0))) (left (y+4.40)) ∧
    moment (left (y+4.40)) (centered y S) K 0 ≤ exp (logCap u v)*Q ((y+4.40)/5) := by
  have hh : ∀ᵐ t ∂left (y+4.40), exp (K*(centered y S t-0)) ≤ envelope y t :=
    (ae_restrict_mem measurableSet_Iio).mono fun _ ht => h.dom ht
  have hi : Integrable (fun t => exp (K*(centered y S t-0))) (left (y+4.40)) :=
    (envelope_int y).restrict.mono_nonneg (by unfold centered; fun_prop)
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hh
  refine ⟨hi,(integral_mono_ae hi (envelope_int y).restrict hh).trans ?_⟩
  apply le_trans _ hm.envelope
  exact setIntegral_le_integral (envelope_int y)
    (Filter.Eventually.of_forall fun t => (envelope_pos y t).le)

end AppendixD.Force
