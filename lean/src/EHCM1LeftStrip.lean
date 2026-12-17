import EFitMemoFaces1
namespace AppendixE.Lane.Window1
set_option maxHeartbeats 250000000
set_option maxRecDepth 62000

theorem checkedLeftStrip : test leftStrip = true := by decide +kernel
#print axioms checkedLeftStrip
end AppendixE.Lane.Window1
