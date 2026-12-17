import EFitExpect

/-! Outward reference cost in density units. Three successor cells are
used in the reference. The last one uses its one-sided predictor. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set End.Ref Heat
open AppendixD.Force (gamma_pos)
set_option maxHeartbeats 3100000
set_option maxRecDepth 8500

def last (z : ℝ) :=
  let m := full z
  let a := inward z
  let h := m 1/m 0
  let lam := 0.0016/(1.04+a.α)
  (a.a-0.16691)*m 0+0.04*m 2-lam*(m 2-m 1*h)

def refPlus (z : ℝ) :=
  let y := N z
  let x := N y
  let v := N x;
  -((raw y).cost (full y)*ratio y (right z)) -
    (raw x).cost (full x)*ratio x (right z) - (last v)*ratio v (right z)

def oriented (z : ℝ) (flip : Bool) := if flip then (raw (-z)).flip else raw z
def pot (z : ℝ) (flip : Bool) :=
  if flip then (oriented z true).cost (full z) - refPlus (-z)*ratio (left z) z
  else refPlus z*ratio (right z) z

theorem oriented_eq (z : ℝ) (flip : Bool) : oriented z flip = data z := by
  unfold oriented;split
  · rw [raw_eq,flip_eq,neg_neg]
  exact raw_eq z

theorem last_eq (z : ℝ) : last z=T z (terminalCorrection z)/γ z := by
  simp only [last,inward_eq,full_mean]
  rw [full_var,full_mass,full_eq]
  change (A (-z)-0.16691)*(M z/γ z)+0.04*((∫ x, (x-z)^2 ∂group z)/γ z) -
    0.0016/(1.04+alpha (-z))*((∫ x, (x-b z)^2 ∂group z)/γ z) = _
  rw [T,ctrl,terminalCorrection,integral_neg,integral_div,integral_const_mul]
  ring

theorem cancel_density (a z x : ℝ) : a/γ z*ratio z x=a/γ x := by
  rw [ratio_eq];have hz := gamma_pos z
  unfold γ;field_simp

theorem plus_eq (z : ℝ) : refPlus z = Price.Vplus z/γ (right z) := by
  simp only [refPlus,raw_eq,reference_cost,last_eq,cancel_density,Price.Vplus,V]
  ring

theorem pot_true (z : ℝ) : pot z true = Price.Vminus z/γ z := by
  simp only [pot,ite_true,oriented_eq,reference_cost,plus_eq,Price.Vminus]
  rw [show right (-z)= -left z by unfold right left;ring,Odds.Arc.even_gamma,cancel_density]
  ring

theorem pot_false (z : ℝ) : pot z false = Price.Vplus z/γ z := by
  simp only [pot,Bool.false_eq_true,ite_false,plus_eq,cancel_density]

def flag (f : Face) : Bool := decide (f=.inner)
theorem pot_eq (z : ℝ) (f : Face) : pot z (flag f) = Price.branchPotential f z/γ z := by
  cases f <;> simp [flag,pot_true,pot_false,Price.branchPotential]

#print axioms pot_eq
end AppendixE.Fit.Compare
