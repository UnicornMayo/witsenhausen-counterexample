import EHCBinding
import ELookup6
import EHCChart18
namespace AppendixE.Lane.Chart
open Case6
set_option maxHeartbeats 88000000
set_option maxRecDepth 60000
theorem binding6 : panel18.binding .terminal g pick = true := by decide +kernel
#print axioms binding6
end AppendixE.Lane.Chart
