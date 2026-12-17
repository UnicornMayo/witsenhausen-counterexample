import FMix
import FPost

/-! Atomic laws and their bounded spreads, interpreted as action measures. -/
noncomputable section
namespace AppendixF.Spread
open MeasureTheory AppendixA AppendixD.Bayes Mix Set
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι] {m s : ι → ℝ} {W : ι → Measure ℝ} {b : ℝ}
def atom (m s : ι → ℝ) := ∑ i, ENNReal.ofReal (m i) • Measure.dirac (s i)
def cloud (m s : ι → ℝ) (W : ι → Measure ℝ) :=
  ∑ i, ENNReal.ofReal (m i) • (W i).map (fun w => s i+w)

instance atom_finite (m s : ι → ℝ) : IsFiniteMeasure (atom m s) := by
  unfold atom
  constructor
  rw [Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem cloud_finite (m s : ι → ℝ) (hw : ∀ i, IsProbabilityMeasure (W i)) :
    IsFiniteMeasure (cloud m s W) := by
  unfold cloud
  constructor
  rw [Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem atom_ne [Nonempty ι] (s : ι → ℝ) (hm : ∀ i, 0 < m i) : atom m s ≠ 0 := by
  rw [← Measure.measure_univ_pos,atom,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))
  exact ENNReal.ofReal_pos.mpr (hm i)

theorem cloud_ne [Nonempty ι] (s : ι → ℝ) (hm : ∀ i, 0 < m i)
    (hw : ∀ i, IsProbabilityMeasure (W i)) : cloud m s W ≠ 0 := by
  rw [← Measure.measure_univ_pos,cloud,Measure.finsetSum_apply]
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,measure_univ,mul_one]
  exact ENNReal.ofReal_pos.mpr (hm i)

theorem p_atom (s : ι → ℝ) (hm : ∀ i, 0 < m i) (y : ℝ) :
    p (atom m s) y = Post.p m s y := by
  unfold p atom den Post.p
  rw [integral_finsetSum_measure (fun i _ => (lk_int measurable_id y).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hm i).le,integral_dirac,smul_eq_mul]
  rfl

theorem p_cloud (s : ι → ℝ) (hm : ∀ i, 0 < m i)
    (hw : ∀ i, IsProbabilityMeasure (W i)) (y : ℝ) :
    p (cloud m s W) y = ∑ i, m i * ∫ w, phi (y-s i-w) ∂W i := by
  unfold p cloud den
  rw [integral_finsetSum_measure (fun i _ => (lk_int measurable_id y).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hm i).le,smul_eq_mul,
    integral_map (by fun_prop) (lk_meas measurable_id y).aestronglyMeasurable]
  simp only [lk,id_eq,sub_add_eq_sub_sub]

theorem cloud_int (s : ι → ℝ) (_hm : ∀ i, 0 < m i)
    (hw : ∀ i, IsProbabilityMeasure (W i)) (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) :
    Integrable (fun x : ℝ => x^2) (cloud m s W) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  apply (integrable_const ((|s i|+b)^2)).mono' (by fun_prop)
  filter_upwards [hb i] with w h
  change ‖(s i+w)^2‖ ≤ (|s i|+b)^2
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg (s i+w)) ((abs_add_le _ _).trans (add_le_add_right h _)) 2
end AppendixF.Spread
