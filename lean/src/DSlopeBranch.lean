import DSlopeSource
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! The branch representative σ includes the two one-sided limits.
The sender S may take either minimizing value at a switch. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1800000

structure Short (S g σ σ' : ℝ → ℝ) (L U y : ℝ) : Prop where
  interval : L < U
  center : y ∈ Icc L U
  radii : y-L ≤ 4.40 ∧ U-y ≤ 4.40
  length : U-L ≤ 8.76
  agreement : EqOn S σ (Ioo L U)
  ordered : MonotoneOn σ (Icc L U)
  smooth : ∀ x ∈ Icc L U, HasDerivWithinAt σ (σ' x) (Icc L U) x
  cont : ContinuousOn σ' (Icc L U)
  stationary : ∀ x ∈ Icc L U, AppendixA.slope g (σ x) = 0.08*(x-σ x)
  low : risk g y ≤ 0.17
  short : ∀ x ∈ Icc L U, risk g (σ x) ≤ 0.30
  displacement : ∀ x ∈ Icc L U, |σ x-y| ≤ 0.133*|x-y|

variable {S g σ σ' : ℝ → ℝ} {L U y x z p : ℝ}
namespace Short

theorem fixed (h : Short S g σ σ' L U y) : σ y = y := by
  have hh := h.displacement y h.center
  simpa [abs_nonpos_iff,sub_eq_zero] using hh

theorem nonneg (h : Short S g σ σ' L U y) (hx : x ∈ Icc L U) : 0 ≤ σ' x := by
  rw [← (h.smooth x hx).derivWithin (uniqueDiffOn_Icc h.interval x hx)]
  exact h.ordered.derivWithin_nonneg

theorem inverse (h : Short S g σ σ' L U y) (hg : Estimator g)
    (hx : x ∈ Icc L U) : σ' x*(0.08+curve g (σ x)) = 0.08 := by
  have hh : HasDerivWithinAt (fun u => 0.08*(u-σ u))
      (curve g (σ x)*σ' x) (Icc L U) x :=
    ((hg.slope_diff (σ x)).comp_hasDerivWithinAt x (h.smooth x hx)).congr_of_mem
      (fun u hu => (h.stationary u hu).symm) hx
  have hd := ((hasDerivAt_id' x).hasDerivWithinAt.sub (h.smooth x hx)).const_mul (0.08:ℝ)
  have h0 := uniqueDiffOn_Icc h.interval x hx
  linarith only [(hh.derivWithin h0).symm.trans (hd.derivWithin h0)]

theorem in_band (h : Short S g σ σ' L U y) (hx : x ∈ Icc L U) :
    σ x ∈ Icc (σ L) (σ U) := by
  exact ⟨h.ordered (left_mem_Icc.mpr h.interval.le) hx hx.1,
    h.ordered hx (right_mem_Icc.mpr h.interval.le) hx.2⟩

theorem band (h : Short S g σ σ' L U y) (hs : Measurable S) :
    Band (group L U) S (σ L) (σ U) := by
  refine ⟨hs,?_⟩
  filter_upwards [group_interior L U] with x hx
  rw [h.agreement hx]
  exact h.in_band (Ioo_subset_Icc_self hx)

theorem lip (h : Short S g σ σ' L U y) (hmax : ∀ x ∈ Icc L U, σ' x ≤ p)
    (hx : x ∈ Icc L U) (hz : z ∈ Icc L U) : |σ x-σ z| ≤ p*|x-z| := by
  have hd (w : ℝ) (hw : w ∈ Icc L U) :
      HasDerivWithinAt (fun v => p*v-σ v) (p*1-σ' w) (Icc L U) w :=
    ((hasDerivAt_id' w).const_mul p).hasDerivWithinAt.sub (h.smooth w hw)
  have hm : MonotoneOn (fun v => p*v-σ v) (Icc L U) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun w hw => (hd w hw).continuousWithinAt)
      (fun w hw => (hd w (interior_subset hw)).mono interior_subset)
      (fun w hw => by simpa using sub_nonneg.mpr (hmax w (interior_subset hw)))
  rcases le_total z x with hxz|hxz
  · rw [abs_of_nonneg (sub_nonneg.mpr hxz),abs_of_nonneg (sub_nonneg.mpr (h.ordered hz hx hxz))]
    linarith only [hm hz hx hxz]
  · rw [abs_of_nonpos (sub_nonpos.mpr hxz),abs_of_nonpos (sub_nonpos.mpr (h.ordered hx hz hxz))]
    linarith only [hm hx hz hxz]

theorem width (h : Short S g σ σ' L U y) (hmax : ∀ x ∈ Icc L U, σ' x ≤ p) :
    0 ≤ σ U-σ L ∧ σ U-σ L ≤ 8.76*min p 0.133 ∧ σ U-σ L ≤ Gap.W := by
  have hl := left_mem_Icc.mpr h.interval.le
  have hu := right_mem_Icc.mpr h.interval.le
  have h₁ := h.displacement L hl
  have h₂ := h.displacement U hu
  rw [abs_of_nonpos (sub_nonpos.mpr h.center.1)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr h.center.2)] at h₂
  have hw : σ U-σ L ≤ 8.76*0.133 := by
    linarith only [h.length,(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  have hp : 0 ≤ p := (h.nonneg hl).trans (hmax L hl)
  have hv := h.lip hmax hu hl
  rw [abs_of_nonneg (sub_nonneg.mpr h.interval.le)] at hv
  refine ⟨sub_nonneg.mpr (h.ordered hl hu h.interval.le),?_,by unfold Gap.W; linarith⟩
  rcases le_total p 0.133 with h'|h'
  · rw [min_eq_left h']
    linarith only [mul_le_mul_of_nonneg_left h.length hp,le_abs_self (σ U-σ L),hv]
  · rw [min_eq_right h']
    exact hw

end Short
end AppendixD.Bayes
