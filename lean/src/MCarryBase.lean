import ARisk
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set
def U : Set ℝ := Ioo 0 1
def R : Measure ℝ := volume.restrict U
theorem U_meas : MeasurableSet U := measurableSet_Ioo
instance R_prob : IsProbabilityMeasure R := by
  constructor
  simp [R,U,Measure.restrict_apply,Real.volume_Ioo]
end MainPaper.Carry
