import EHCBinding
import ELookup5
import EHCChart17
namespace AppendixE.Lane.Chart
open Case5
set_option maxHeartbeats 88000000
set_option maxRecDepth 60000
theorem binding5 : panel17.binding .outer g pick = true := by decide +kernel
#print axioms binding5
end AppendixE.Lane.Chart
