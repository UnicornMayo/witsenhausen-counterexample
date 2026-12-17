import EFitBase

/-! Finite Gaussian mixtures and their posterior averages. The index set
may include distinct indices at the same site. -/
noncomputable section
namespace AppendixF.Post
open MeasureTheory AppendixA
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def p (m s : ι → ℝ) (y : ℝ) := ∑ i, m i * phi (y - s i)

def T (m s : ι → ℝ) (f : ι → ℝ → ℝ) (y : ℝ) :=
  (∑ i, m i * phi (y - s i) * f i y) / p m s y

def πw (m s : ι → ℝ) (i : ι) (y : ℝ) := m i * phi (y - s i) / p m s y

def g (m s : ι → ℝ) := T m s (fun i _ => s i)

def C (s : ι → ℝ) (f : ι → ℝ → ℝ) (i : ι) (y : ℝ) :=
  (y-s i)*f i y - deriv (f i) y

def Var (m s : ι → ℝ) (f : ι → ℝ → ℝ) (y : ℝ) :=
  T m s (fun i x => f i x ^ 2) y - T m s f y ^ 2

variable [Nonempty ι]
def diameter (s : ι → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty s - Finset.univ.inf' Finset.univ_nonempty s
def cD (s : ι → ℝ) := max 1 (diameter s ^ 2 / 4)

theorem pos (m s : ι → ℝ) (hm : ∀ i, 0 < m i) (y : ℝ) :
    0 < p m s y :=
  Finset.sum_pos (fun i _ => mul_pos (hm i) (phi_pos _)) Finset.univ_nonempty

#print axioms pos
end AppendixF.Post
