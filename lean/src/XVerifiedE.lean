import XRiskSite
import XShiftSite
import XFiniteSite
import XReflect
import XComparison
import XMotionBox
import XMidSmooth
import XMidRms
import XRankCuts
import XSpectral
import VerifiedABCDEF

/-! Appendices A and E at manuscript revision 08e9d14. This file is the public
entry point. The alternative proof of the lower bound uses the general
site and group estimates linked in XRouted. -/
noncomputable section
namespace WitsExt
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD

theorem minimizer_lower {S g : ℝ → ℝ} (hs : Measurable S) (hg : Measurable g)
    (ho : Minimizes S g) : ENNReal.ofReal 0.1669091 ≤ J S g :=
  WitsRechecked.AppendixABCDE.minimizer_lower hs hg ho

theorem all_policies (attained : ∃ T k : ℝ → ℝ, Measurable T ∧ Measurable k ∧ Minimizes T k)
    {S g : ℝ → ℝ} (hs : Measurable S) (hg : Measurable g) :
    ENNReal.ofReal 0.1669091 ≤ J S g :=
  WitsRechecked.AppendixABCDE.all_policies attained hs hg

/-- Lemma E.10. All comparison coordinates and both one-sided
choices at zero are covered before selecting a policy. -/
theorem reference_test (f : AppendixE.Face) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (hy : y ∈ Set.Icc (-1) 1) :
    Chart.Conclusion (AppendixE.Fit.Compare.edge f x y) f :=
  Chart.closed_square AppendixABCDE.comparison f hx hy

theorem mean_test {e : AppendixE.Edge} {f : AppendixE.Face} (hf : f.Valid e)
    (hd : e.d ∈ Set.Icc e.floor 8.26) : Chart.Conclusion e f :=
  Chart.uniform_test AppendixABCDE.comparison hf hd

#print axioms reference_test
#print axioms mean_test
#print axioms minimizer_lower
#print axioms all_policies
#print axioms cor_mid_rms
end WitsExt
