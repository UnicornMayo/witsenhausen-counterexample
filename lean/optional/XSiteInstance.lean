import XJoint
import XFinite
import AAction

/-! The two local comparisons in the A–F kernel package follow from the
general lemma. The functions used by the grid have exactly these prices. -/
noncomputable section
namespace WitsExt.Site
open Set AppendixA AppendixC.Source AppendixC.Source.Book
set_option maxHeartbeats 2200000

#print axioms price_eq
#print axioms price_joint
#print axioms clipped_joint
#print axioms local_cost
end WitsExt.Site
