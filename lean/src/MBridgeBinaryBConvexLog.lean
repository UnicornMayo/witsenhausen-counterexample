import MBridgeBinaryBConvexDomain

/-!
Log convexity before substituting u. Multiplication by exp(−r) preserves
convexity in the enlarged list of variables. Setting r to the endpoint
logarithms gives the result without taking the logarithm of either cᵢ.
-/
noncomputable section
namespace AppendixB.Binary
open Real
variable {c a b : ℝ}

private theorem scaled (c x y r : ℝ) :
    exp x * (1+c*exp y) * exp (-r) = exp (x-r) + c * exp (x+y-r) := by
  rw [exp_sub,exp_sub,exp_add,exp_neg]
  ring

private theorem branch_convex (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (x y X Y r s : ℝ) :
    exp (a*x+b*X) * (1+c*exp (a*y+b*Y)) * exp (-(a*r+b*s)) ≤
    a * (exp x * (1+c*exp y) * exp (-r)) + b * (exp X * (1+c*exp Y) * exp (-s)) := by
  rw [scaled,scaled,scaled,
    show a*x+b*X-(a*r+b*s) = a*(x-r)+b*(X-s) by ring,
    show a*x+b*X+(a*y+b*Y)-(a*r+b*s) = a*(x+y-r)+b*(X+Y-s) by ring]
  linarith only [exp_mix ha hb hab (x-r) (X-s),
    mul_le_mul_of_nonneg_left (exp_mix ha hb hab (x+y-r) (X+Y-s)) hc]

private theorem scaled_convex (p : Params) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (ξ L z u η M w v r s : ℝ) :
    raw p (a*ξ+b*η) (a*L+b*M) (a*z+b*w) (a*u+b*v) * exp (-(a*r+b*s)) ≤
    a * (raw p ξ L z u * exp (-r)) + b * (raw p η M w v * exp (-s)) := by
  unfold raw
  rw [show a*u+b*v+(a*z+b*w)/2-(a*L+b*M) = a*(u+z/2-L)+b*(v+w/2-M) by ring,
    show -p.α₁*(2*(a*u+b*v)+(a*z+b*w)+(a*ξ+b*η)/4) =
      a*(-p.α₁*(2*u+z+ξ/4))+b*(-p.α₁*(2*v+w+η/4)) by ring,
    show a*u+b*v-(a*z+b*w)/2 = a*(u-z/2)+b*(v-w/2) by ring,
    show -p.α₂*(2*(a*u+b*v)-(a*z+b*w)+(a*ξ+b*η)/4) =
      a*(-p.α₂*(2*u-z+ξ/4))+b*(-p.α₂*(2*v-w+η/4)) by ring]
  linarith only [branch_convex p.hc₁ ha hb hab
    (u+z/2-L) (-p.α₁*(2*u+z+ξ/4)) (v+w/2-M) (-p.α₁*(2*v+w+η/4)) r s,
    branch_convex p.hc₂ ha hb hab
    (u-z/2) (-p.α₂*(2*u-z+ξ/4)) (v-w/2) (-p.α₂*(2*v-w+η/4)) r s]

theorem raw_convex (p : Params) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (ξ L z u η M w v : ℝ) :
    log (raw p (a*ξ+b*η) (a*L+b*M) (a*z+b*w) (a*u+b*v)) ≤
      a * log (raw p ξ L z u) + b * log (raw p η M w v) := by
  apply exp_le_exp.mp
  rw [exp_log (raw_pos _ _ _ _ _),← div_le_one (exp_pos _),div_eq_mul_inv,← exp_neg]
  apply (scaled_convex p ha hb hab ξ L z u η M w v _ _).trans
  rw [exp_neg,exp_log (raw_pos _ _ _ _ _),mul_inv_cancel₀ (raw_pos _ _ _ _ _).ne',
    exp_neg,exp_log (raw_pos _ _ _ _ _),mul_inv_cancel₀ (raw_pos _ _ _ _ _).ne',
    mul_one,mul_one,hab]

#print axioms raw_convex
end AppendixB.Binary
