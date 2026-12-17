import EHeatCells
import EEndHeatValid
import AFinishExp

/-! Upper tangent after a linear shear. The cubic Taylor polynomial is
a global lower bound on the exponential even when its argument is negative. -/
noncomputable section
namespace AppendixE.Laplace
open Real AppendixA
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def A (d y : ℝ) := (d-y)*y-3
def B (d y : ℝ) := y*A d y-d
def energy (s L d y : ℝ) := y^2/2-s*(d*(y-d/2)-L)
def cubic (t : ℝ) := 1+t+t^2/2+t^3/6

def Plane (P : ℝ → ℝ → ℝ) (d₀ l s e k : ℝ) :=
  ∀ d : ℝ, d₀ ≤ d → ∀ y : ℝ, d*P d y ≤ k*cubic (energy s l d y-e)

theorem of_grid {P : ℝ → ℝ → ℝ} {d₀ l s e k : ℝ} (a : ℝ) (p : Sign.Grid) (M : ℝ)
    (hM : 0 < M) (ht : p.all HalfPlane.entire = true)
    (h : ∀ x y : ℝ, HalfPlane.eval x y p =
      M*(k*cubic (energy s l (d₀+x) (y+a+s*x)-e) - (d₀+x)*P (d₀+x) (y+a+s*x))) :
    Plane P d₀ l s e k := by
  intro d hd y
  have hp := HalfPlane.valid (sub_nonneg.mpr hd) (y-a-s*(d-d₀)) ht
  rw [h,show d₀+(d-d₀)=d by ring,show y-a-s*(d-d₀)+a+s*(d-d₀)=y by ring] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hM)

theorem scaled {P : ℝ → ℝ → ℝ} {d₀ l s e k d L : ℝ} (h : Plane P d₀ l s e k)
    (hk : 0 ≤ k) (hs : 0 ≤ s) (hd : d₀ ≤ d) (hl : l ≤ L) (y : ℝ) :
    d*P d y*phi y ≤ k*exp (-e)/√(2*π)*exp (-s*(d*(y-d/2)-L)) := by
  have he := (h _ hd y).trans (mul_le_mul_of_nonneg_left
    ((exp_three _).trans (exp_le_exp.mpr (show energy s l d y-e ≤ energy s L d y-e by
      unfold energy;linarith only [mul_le_mul_of_nonneg_left hl hs]))) hk)
  apply (mul_le_mul_of_nonneg_right he (phi_pos y).le).trans
  apply le_of_eq
  rw [phi,mul_div_assoc',div_mul_eq_mul_div,mul_assoc,←exp_add,
    mul_assoc,←exp_add]
  unfold energy
  ring_nf

#print axioms of_grid
end AppendixE.Laplace
