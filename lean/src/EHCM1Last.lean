import EFitMemoFaces1
namespace AppendixE.Lane.Window1
set_option maxHeartbeats 250000000
set_option maxRecDepth 62000

theorem checkedLast : test [lastCell] = true := by decide +kernel
#print axioms checkedLast
end AppendixE.Lane.Window1
