import MBridgeBranchesJoint
import ERefitReceiver

namespace MainPaper.Branches
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD

/-- Apply the optimal-sender conclusion to any receiver of an optimal pair. -/
theorem arbitrary_receiver {S g T h : ℝ → ℝ} (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g)
    (ht : Measurable T) (hh : Measurable h) (hb : J T h ≤ ENNReal.ofReal 0.16692231009566) :
    HasVersion S :=
  optimal_version_of_feasible hs (AppendixE.Receiver.optimal hs hg ho).1 ht hh hb

#print axioms arbitrary_receiver
end MainPaper.Branches
