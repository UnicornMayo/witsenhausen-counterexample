import DOverlapExtended
/-! D.4 for ordered fitted means. Supports may overlap. -/
noncomputable section
namespace AppendixD.Overlap
open MeasureTheory Set Real AppendixA Bayes
set_option maxHeartbeats 1800000
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S T : ℝ → ℝ}

theorem order_iff_ratio (hm : 0 < μ univ) (hn : 0 < ν univ)
    (hs : Measurable S) (ht : Measurable T) :
    (∀ y, mean μ S y ≤ mean ν T y) ↔ Monotone (fun y => den ν T y / den μ S y) := by
  have hd (y : ℝ) : HasDerivAt (fun y => den ν T y / den μ S y)
      ((mean ν T y - mean μ S y)*(den ν T y / den μ S y)) y := by
    have hp := pos hm hs y
    convert (score hn ht y).div (score hm hs y) hp.ne' using 1 <;> try rfl
    field_simp
    ring
  constructor
  · intro ho
    exact monotone_of_hasDerivAt_nonneg hd fun y =>
      mul_nonneg (sub_nonneg.mpr (ho y)) (div_pos (pos hn ht y) (pos hm hs y)).le
  · intro ho y
    have hh := ho.deriv_nonneg (x:=y)
    rw [(hd y).deriv] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (div_pos (pos hn ht y) (pos hm hs y)))

end AppendixD.Overlap
