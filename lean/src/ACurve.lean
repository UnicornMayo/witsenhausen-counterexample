import ARisk
noncomputable section
namespace AppendixA

def curveAt (g : ℝ → ℝ) (s y : ℝ) := ((y^2-1)*(err g s y)^2-4*y*err g s y+2)*phi y
def curve (g : ℝ → ℝ) (s : ℝ) := ∫ y, curveAt g s y

end AppendixA
