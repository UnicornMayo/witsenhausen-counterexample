import EFitMemoFaces2
namespace AppendixE.Lane.Window2
set_option maxHeartbeats 250000000
set_option maxRecDepth 62000

theorem checkedRightMass : test rightMass = true := by decide +kernel
#print axioms checkedRightMass
end AppendixE.Lane.Window2
