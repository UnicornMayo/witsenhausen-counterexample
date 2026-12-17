import EHCBinding
import ELookup4
import EHCChart08
namespace AppendixE.Lane.Chart
open Case4
set_option maxHeartbeats 88000000
set_option maxRecDepth 60000
theorem binding4 : panel08.binding .inner g pick = true := by decide +kernel
#print axioms binding4
end AppendixE.Lane.Chart
