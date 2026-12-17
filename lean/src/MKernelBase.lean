import FSpreadHermite
import MOrderedGaussianOrder
import DSlopeIBP
noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixE.Series AppendixF

def L (j : ℕ) (h z : ℝ) := h * ((h-z)*H j z - deriv (H j) z)
def A (μ : Measure ℝ) (y : ℝ) := deriv (Mix.g μ) y + Mix.g μ y * (Mix.g μ y - y)
def B (μ : Measure ℝ) (y : ℝ) := Mix.g μ y - y
def post (μ : Measure ℝ) (j : ℕ) (s y : ℝ) :=
  (∫ w, phi (y-w) * L j (w-s) (y-s) ∂μ) / Mix.p μ y
end MainPaper.Kernel
