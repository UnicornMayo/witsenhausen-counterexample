import MStrictKernelDiff
import MStrictEnergy

/-! Pairing a smooth test with the Gaussian rank-change operator. The
common bound only needs control of the actions on the test support. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry AppendixA AppendixF
set_option maxHeartbeats 1800000
variable {Q T f : ℝ → ℝ} {a : ℝ}

namespace Regular
variable (b : Regular Q T a)
include b

theorem test_range (hf : Test U f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ tsupport f, |T u| ≤ M := by
  by_cases h : (tsupport f).Nonempty
  · obtain ⟨l,hl⟩ := hf.compact.exists_isLeast h
    obtain ⟨r,hr⟩ := hf.compact.exists_isGreatest h
    refine ⟨max |T l| |T r|, (abs_nonneg _).trans (le_max_left _ _), fun u hu => abs_le.mpr ⟨?_,?_⟩⟩
    · exact (neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans
        (b.ordered (hf.2 hl.1) (hf.2 hu) (hl.2 hu))
    exact (b.ordered (hf.2 hu) (hf.2 hr.1) (hr.2 hu)).trans
      ((le_abs_self _).trans (le_max_right _ _))
  exact ⟨0, le_rfl, fun u hu => (h ⟨u,hu⟩).elim⟩

theorem row_bound (hf : Test U f) :
    ∃ B : ℝ → ℝ, MemLp B 2 (obs (R.map T)) ∧ ∀ y u,
      ‖deriv f u * K (R.map T) (T u) y‖ ≤ B y := by
  obtain ⟨M,hM,hT⟩ := b.test_range hf
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨B,hB,h⟩ := kernel_bound (law_ne b.signal) hM
  refine ⟨fun y => C*B y, hB.const_mul _, fun y u => ?_⟩
  by_cases hu : u ∈ tsupport f
  · rw [norm_mul, Real.norm_eq_abs (deriv f u)]
    exact mul_le_mul (hf' u) (h _ (hT u hu) y).1 (norm_nonneg _) hC.le
  rw [deriv_of_notMem_tsupport hu, zero_mul, norm_zero]
  exact mul_nonneg hC.le ((norm_nonneg _).trans (h 0 (by simpa using hM) y).1)

private theorem row_meas (f : ℝ → ℝ) :
    Measurable (fun p : ℝ × ℝ => deriv f p.2 * K (R.map T) (T p.2) p.1) := by
  have hT := b.signal
  have hg := MainPaper.Ordered.g_meas (R.map T)
  have hd := measurable_deriv f
  unfold K phi
  fun_prop

theorem row_int (hf : Test U f) (y : ℝ) :
    Integrable (fun u => deriv f u * K (R.map T) (T u) y) R := by
  obtain ⟨B,_,h⟩ := b.row_bound hf
  have hm := (b.row_meas f).comp ((measurable_const (a:=y)).prodMk measurable_id)
  exact (integrable_const (B y)).mono' hm.aestronglyMeasurable (ae_of_all _ (h y))

theorem change_mem (hf : Test U f) : MemLp (change T f) 2 (obs (R.map T)) := by
  obtain ⟨B,hB,h⟩ := b.row_bound hf
  have hm : StronglyMeasurable (change T f) :=
    (b.row_meas f).stronglyMeasurable.integral_prod_right' (ν:=R)
  apply hB.mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  have hq := norm_integral_le_of_norm_le_const
    (f:=fun u => deriv f u * K (R.map T) (T u) y) (ae_of_all R (h y))
  rw [probReal_univ, mul_one] at hq
  exact hq

theorem pair (hf : Test U f) (g : Hilb (R.map T)) :
    inner ℝ g ((b.change_mem hf).toLp (change T f)) =
      ∫ u in U, deriv f u * inner ℝ g (kernel (law_ne b.signal) (T u)) := by
  have : SigmaFinite (obs (R.map T)) := by unfold obs; infer_instance
  let F := fun y u => g y * (deriv f u * K (R.map T) (T u) y)
  have hm : Measurable (Function.uncurry F) :=
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst).mul (b.row_meas f)
  obtain ⟨B,hB,h⟩ := b.row_bound hf
  have hi : Integrable (Function.uncurry F) ((obs (R.map T)).prod R) := by
    apply (((Lp.memLp g).norm.integrable_mul hB).comp_fst R).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    unfold Function.uncurry F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h p.1 p.2) (norm_nonneg _)
  rw [L2.inner_def]
  trans ∫ y, ∫ u, F y u ∂R ∂obs (R.map T)
  · apply integral_congr_ae
    filter_upwards [(b.change_mem hf).coeFn_toLp] with y hy
    rw [Real.inner_apply, hy]
    unfold F
    rw [integral_const_mul]
    rfl
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [inner_kernel (law_ne b.signal), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)

#print axioms test_range
#print axioms row_bound
#print axioms row_int
#print axioms change_mem
#print axioms pair
end Regular
end MainPaper.Strict
