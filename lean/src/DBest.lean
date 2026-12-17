import DOptimal

/-! The full policy comparison forces pointwise minimizing actions almost
everywhere. A replacement is made precisely where it decreases the local
cost. Hence its cost is integrable even for an unbounded alternative. -/
noncomputable section
namespace AppendixD.Force
open AppendixA MeasureTheory Bayes
set_option maxHeartbeats 1200000
variable {S T g : ℝ → ℝ}

theorem Optimal.congr (h : Optimal S g) (he : S =ᵐ[source] T) : Optimal T g := by
  have hc : (fun x => cost g x (S x)) =ᵐ[source] (fun x => cost g x (T x)) := by
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨h.finite.congr hc,?_⟩
  intro U f hu hf hi hj
  exact (integral_congr_ae hc).symm.le.trans (h.compare U f hu hf hi hj)

theorem Optimal.best_vs (ht : Optimal S g) (hs : Measurable S) (hg : Estimator g)
    (hT : Measurable T) : ∀ᵐ x ∂source, cost g x (S x) ≤ cost g x (T x) := by
  have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr fun y =>
    (hg.risk_diff y).continuousAt
  have hm (W : ℝ → ℝ) (hW : Measurable W) : Measurable (fun x => cost g x (W x)) := by
    unfold cost
    exact (measurable_const.mul ((hW.sub measurable_id).pow_const 2)).add
      (hr.measurable.comp hW)
  let U := fun x => if cost g x (T x) < cost g x (S x) then T x else S x
  have hU : Measurable U := Measurable.ite (measurableSet_lt (hm _ hT) (hm _ hs)) hT hs
  have hboth (x : ℝ) : cost g x (U x) ≤ cost g x (S x) ∧ cost g x (U x) ≤ cost g x (T x) := by
    unfold U
    split
    · exact ⟨le_of_lt (by assumption),le_rfl⟩
    exact ⟨le_rfl,le_of_not_gt (by assumption)⟩
  have hi : Integrable (fun x => cost g x (U x)) source := by
    refine ht.finite.mono_nonneg (hm _ hU).aestronglyMeasurable (ae_of_all _ ?_)
      (ae_of_all _ fun x => (hboth x).1)
    intro x
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (risk_nonneg _ _)
  have hh := ht.compare U g hU hg.measurable (ae_of_all _ fun x => hg.int_risk (U x)) hi
  have hnn (x : ℝ) : 0 ≤ cost g x (S x)-cost g x (U x) := sub_nonneg.mpr (hboth x).1
  have hz : (∫ x, cost g x (S x)-cost g x (U x) ∂source) = 0 := by
    apply le_antisymm _ (integral_nonneg hnn)
    rw [integral_sub ht.finite hi]
    exact sub_nonpos.mpr hh
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) (ht.finite.sub hi)).mp hz
  filter_upwards [he] with x hx
  change cost g x (S x)-cost g x (U x) = 0 at hx
  exact (sub_eq_zero.mp hx).le.trans (hboth x).2

theorem Optimal.best_ae (ht : Optimal S g) (hs : Measurable S) (hg : Estimator g) :
    ∀ᵐ x ∂source, Minimum g x (S x) := by
  have hq : ∀ᵐ x ∂source, ∀ q : ℚ, cost g x (S x) ≤ cost g x q :=
    ae_all_iff.mpr fun q => ht.best_vs hs hg (T:=fun _ => (q:ℝ)) measurable_const
  filter_upwards [hq] with x hx
  have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr fun y =>
    (hg.risk_diff y).continuousAt
  have hc : Continuous (cost g x) := by unfold cost; fun_prop
  intro v
  exact Rat.denseRange_cast.induction_on (p:=fun y => cost g x (S x) ≤ cost g x y) v
    (isClosed_le continuous_const hc) hx

#print axioms Optimal.congr
#print axioms Optimal.best_vs
#print axioms Optimal.best_ae
end AppendixD.Force
