import MCarryBase

/-! Rank maps in Theorem 3.2. Using the identity extension to the real
line lets us use the ordinary inverse of an order isomorphism. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set

structure Shift where
  v : ℝ ≃o ℝ
  off : ∀ u ∉ U, v u = u
  w : ℝ → ℝ
  nonneg : ∀ u, 0 ≤ w u
  meas : Measurable w
  bounded : ∃ C : ℝ, ∀ u, w u ≤ C
  push : (R.withDensity (fun u => ENNReal.ofReal (w u))).map v = R

theorem mem_iff_off {v : ℝ → ℝ} (hv : Function.Injective v)
    (off : ∀ u ∉ U, v u = u) (u : ℝ) : v u ∈ U ↔ u ∈ U := by
  constructor
  · intro h
    by_contra hu
    exact hu (off u hu ▸ h)
  · intro h
    by_contra hu
    exact hu ((hv (off (v u) hu)).symm ▸ h)

namespace Shift
variable (D : Shift)
theorem mem_iff (u : ℝ) : D.v u ∈ U ↔ u ∈ U := mem_iff_off D.v.injective D.off u

theorem inv_mem_iff (u : ℝ) : D.v.symm u ∈ U ↔ u ∈ U := by
  simpa only [OrderIso.apply_symm_apply] using (D.mem_iff (D.v.symm u)).symm

theorem map_inv : R.map D.v.symm = R.withDensity (fun u => ENNReal.ofReal (D.w u)) := by
  conv_lhs => rw [← D.push]
  rw [Measure.map_map D.v.symm.continuous.measurable D.v.continuous.measurable,
    show (D.v.symm ∘ D.v : ℝ → ℝ) = id by ext; simp, Measure.map_id]

theorem map_T {T : ℝ → ℝ} (hT : Measurable T) :
    R.map (T ∘ D.v.symm) = (R.withDensity (fun u => ENNReal.ofReal (D.w u))).map T := by
  rw [← Measure.map_map hT D.v.symm.continuous.measurable, D.map_inv]

#print axioms mem_iff
#print axioms inv_mem_iff
#print axioms map_inv
#print axioms map_T
end Shift
end MainPaper.Carry
