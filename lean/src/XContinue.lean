import EEndControl

/-! The nominal predictor, potential and credit use the Gaussian fields. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
open WitsExt.Continuation (gaussian)

instance groupFinite (z : ℝ) : IsFiniteMeasure (group z) := by unfold group;infer_instance

def stiffness (z : ℝ) := 1.04 + alpha z + alpha (-z)
def b (z : ℝ) := (∫ x, x ∂group z) / M z
def k (z : ℝ) := 0.04 / stiffness z
def v (z x : ℝ) := k z * (x-b z)
def P (z : ℝ) := ∫ x, (v z x)^2 ∂group z
def u (z : ℝ) := P z / M z
def skew (z : ℝ) := ∫ x, (v z x)^3 ∂group z

def w (z x : ℝ) := nominal (A z) (beta z) (u z) (v z x)

def F (z x : ℝ) :=
  0.04*(x-z)^2 - stiffness z*(v z x)^2 + w z x + w (-z) (-x) - 0.16691

def H (z : ℝ) := ∫ x, F z x ∂group z

def terminalCorrection (z : ℝ) :=
  ∫ x, -(0.0016*(x-b z)^2 / (1.04 + alpha (-z))) ∂group z

def T (z c : ℝ) := ctrl z + M z*(A (-z)-0.16691) + c

def V (z c : ℝ) := -H (N z)-H (N (N z))-T (N (N (N z))) c

def potential (z : ℝ) :=
  if 0 < z then V z (terminalCorrection (N (N (N z))))
  else if z < 0 then H z-V (-z) (terminalCorrection (N (N (N (-z)))))
    else H 0/2

def absent (z x : ℝ) :=
  let χ := -alpha z-u z
  0.5*(u z)^2+χ*(v z x)^2-(2*χ*v z x)^2

def δ (z x : ℝ) := absent z x - w z x
def credit (z ε : ℝ) := (∫ x, δ z x ∂group z) - ε
def E (z ε : ℝ) := -credit z ε - M z*A z
def B (z : ℝ) := M z*A z + M (N z)*A (-N z)
def U (z c ε : ℝ) := V z c + credit z ε - 0.16691*tail (right z)

def continuationBound (z ε : ℝ) :=
  keep (right z) (N z) + (B z+B (N z)+B (N (N z))) +
  0.16691*tail (right (N (N (N z)))) + E z ε - saving (N z) -
  (stiffness (N z)-0.012)*P (N z)

theorem int_group (z : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (group z) :=
  gaussian.int_group z hf

theorem v_cont (z : ℝ) : Continuous (v z) := gaussian.v_cont z

end AppendixE.End.Ref
end

/-! Lemma E.7 on the exact Gaussian nominal fields. The only input from
the planned radii is the matching equation and the positivity of R.
No coefficient estimates or numerical mean cutoffs enter this result. -/
noncomputable section
namespace WitsExt.Continuation
open MeasureTheory AppendixE.End.Ref
set_option maxHeartbeats 1600000

abbrev CubicBounds := gaussian.CubicBounds

theorem corrected_cubic (z B : ℝ) :
    (∫ x, B * ((v z x)^3 - 3 * u z * v z x) ∂group z) / M z =
       B * (skew z / M z) :=
  gaussian.corrected_cubic z B

/-- Specialization to the reference heat coefficients and matching radius.
In particular ε is free and c is the integral of the last correction. -/
theorem reference_continuation {z c ζ ξ : ℝ}
    (h₁ : CubicBounds (N z) ζ) (h₂ : CubicBounds (N (N z)) ξ)
    (hm : (N (N z) + N (N (N z))) / 2 ≤ right (N (N z)))
    (hc : c ≤ 0) (ε : ℝ) :
    -U z c ε ≤ keep (right z) (N z) + (B z + B (N z) + B (N (N z))) +
      0.16691 * tail (right (N (N (N z)))) + E z ε - saving (N z) -
      (stiffness (N z) - ζ) * P (N z) :=
  gaussian.reference_continuation (z := z) h₁ h₂ hm hc (credit z ε)

#print axioms corrected_cubic
#print axioms reference_continuation
end WitsExt.Continuation
