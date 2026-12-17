import EFitChange

/-! A signed support for the backwards Gaussian integral. A trial
density controls the integral at one center. The tangent is imposed
only after replacing the positive exponential by this lower density,
so its affine factor requires no sign test. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real MeasureTheory Set Stop
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

structure Frame (K : Type) where
  z₀ : K
  r₀ : K
  p : K
  q : K
  sharp : Bool

namespace Frame
section
variable {K : Type} [Field K] (c : Frame K)
def b := if c.sharp then (159:K)/50 else 23/10
def w := c.r₀+c.b
def X := (c.z₀+c.r₀)*c.w/25-c.w^2/50
def B := c.w^2/50
def u₁ (z r : K) := (c.w*(z-c.z₀)+(c.z₀+c.r₀+c.w)*(r-c.r₀)+(z-c.z₀)*(r-c.r₀))/25
def u₂ (r : K) := c.w*(r-c.r₀)/25
def A (z r : K) := c.p*c.u₁ z r - c.q*c.u₂ r
def M (z r : K) := (1-c.A z r)*low 0 c.X c.B +
  c.u₁ z r*low 1 c.X c.B - c.u₂ r*low 2 c.X c.B
end

variable (c : Frame ℝ) (z r : ℝ)
def f (t : ℝ) := (1-c.A z r+c.u₁ z r*t-c.u₂ r*t^2)*F c.X c.B t

theorem trial (j : ℕ) : Continuous (fun t => t^j * F c.X c.B t) := by
  have hv : Continuous (fun t => pol 14 (c.X*t)) := (pol_cont _).comp (by fun_prop)
  unfold F;fun_prop

theorem average : unit (c.f z r) = c.M z r := by
  let m := fun j : ℕ => fun t => t^j*F c.X c.B t
  have hv (j : ℕ) : Continuous (m j) := c.trial _
  have hm (j : ℕ) : unit (m j) = low j c.X c.B := F_eval _ _ _
  have hf : c.f z r = fun t => 1*((1-c.A z r)*m 0 t + c.u₁ z r*m 1 t) +
      (-c.u₂ r)*m 2 t := by ext t;unfold f m;ring
  rw [hf,u_linear (f:=fun t => (1-c.A z r)*m 0 t+c.u₁ z r*m 1 t)
      (by exact (continuous_const.mul (hv _)).add (continuous_const.mul (hv _))) (hv 2),
      u_linear (hv 0) (hv 1),hm,hm,hm,M]
  ring

theorem support (hx : 0 ≤ c.X) : exp (c.A z r)*c.M z r ≤ C (z+r) (r+c.b) := by
  have hv : Continuous (fun t => pol 14 (c.X*t)) := (pol_cont _).comp (by fun_prop)
  rw [←c.average,unit,←intervalIntegral.integral_const_mul]
  refine u_mono (f:=fun t => exp (c.A z r)*c.f z r t)
    (by unfold f F;fun_prop) (by fun_prop) ?_
  intro t ht
  let d := -c.A z r+c.u₁ z r*t-c.u₂ r*t^2
  have hd : 1-c.A z r+c.u₁ z r*t-c.u₂ r*t^2 ≤ exp d := by
    linarith only [add_one_le_exp d,show d= -c.A z r+c.u₁ z r*t-c.u₂ r*t^2 by rfl]
  have hh := F_bound hx (show 0 ≤ c.B by unfold B;positivity) ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hd hh.2 hh.1 (exp_pos _).le)
    (exp_pos (c.A z r)).le).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  unfold d
  have he : 0 ≤ 2*t-t^2 := by nlinarith only [ht.1,ht.2]
  unfold u₁ u₂ X B w
  linarith only [mul_nonneg (sq_nonneg (r-c.r₀)) he]

#print axioms support
end Frame
end AppendixE.Fit.Gauge
