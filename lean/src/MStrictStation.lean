import MCarryPolicy
import ADeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Stationarity of minimizing actions gives strict ordering for any
positive control coefficient. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry AppendixA AppendixF

variable {G : Measure ℝ} [IsProbabilityMeasure G] {a : ℝ} {S : ℝ → ℝ}

theorem policy_stationary (P : Policy G a S) (x : ℝ) :
    2*a*(S x-x) + AppendixA.slope (Mix.g (G.map S)) (S x) = 0 := by
  have hne : G.map S ≠ 0 := by
    rw [← Measure.measure_univ_pos,Measure.map_apply P.mono.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]
    exact zero_lt_one
  have hg := Mix.estimator hne
  have hmin : IsLocalMin (fun s => a*(s-x)^2 + risk (Mix.g (G.map S)) s) (S x) :=
    Filter.Eventually.of_forall (P.best x)
  have h := hmin.hasDerivAt_eq_zero
    (((((hasDerivAt_id' (S x)).sub_const x).pow 2).const_mul a).add (hg.risk_diff (S x)))
  norm_num at h
  linarith only [h]

theorem sender_strict (P : Policy G a S) : StrictMono S := by
  intro x y hxy
  apply (P.mono hxy.le).lt_of_ne
  intro he
  have hx := policy_stationary P x
  rw [he] at hx
  linarith only [hx,policy_stationary P y,mul_pos P.pos (sub_pos.mpr hxy)]

theorem policy_strict (P : Policy G a S) (q : Quantile G) : StrictMonoOn (S ∘ q.Q) U :=
  fun _ hx _ hy hxy => sender_strict P (q.strict hx hy hxy)

#print axioms policy_stationary
#print axioms policy_strict
end MainPaper.Strict
