import ESpaceLogistic
import ABase

/-! The probabilists' Hermite normalization and the observation-side
heat coefficients. The derivative convention is negative in L. -/
noncomputable section
namespace AppendixE.Series
open Real MeasureTheory AppendixA

def H : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => x*H (n+1) x-(n+1:ℝ)*H n x

def heat (d L : ℝ) (n : ℕ) :=
  (∫ y, phi y * H n y * Space.K (d*y-L)) / d^n

def μ (n : ℕ) := ∫ y : ℝ, phi y * |y|^n

def ψ (n : ℕ) (x : ℝ) := phi x * H n x

def center (D L : ℝ) (n : ℕ) := ∫ t, Space.K t * ψ n ((t+L)/D)

end AppendixE.Series
