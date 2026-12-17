import EDerivatives1
import EDerivatives2
import EDerivatives3
import EDerivatives4
import EDerivatives5
import EDerivatives6
import EOddsAssemble

/-! Strong convexity along the genuine segment in mass coordinates.
The six rows are exhaustive for the physical group means. -/
namespace AppendixE.Price
open AppendixE.Dual
theorem allRows : Odds.Arc.ETests := ⟨row1,row2,row3,row4,row5,row6⟩
theorem curvature : Segments witness := segments allRows.paths
#print axioms allRows
#print axioms curvature
end AppendixE.Price
