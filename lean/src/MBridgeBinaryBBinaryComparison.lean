import MBridgeBinaryBBinaryScale
import MBridgeBinaryBConvex
import MBridgeBinaryBPrekopa

/-! Joint concavity and strict increase in the squared separation, including
the boundary of the two signed allowance inequalities. -/
noncomputable section
namespace AppendixB.Binary
open Real MeasureTheory AppendixA
set_option maxHeartbeats 1800000
variable {p : Params} {ξ η L M a b : ℝ}

private lemma log_kernel (p : Params) (ξ L z : ℝ) :
    log (kernel p ξ L z) = -log (√(2*π))-log (den p ξ L z) := by
  rw [kernel,one_div,log_inv,log_mul (by positivity) (den_pos p ξ L z).ne']
  ring

theorem concave (hx : Domain p ξ L) (hy : Domain p η M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*F p ξ L + b*F p η M ≤ F p (a*ξ+b*η) (a*L+b*M) := by
  have hm := domain_convex hx hy ha hb hab
  rw [normalized p hx.1,normalized p hy.1,normalized p hm.1]
  apply prekopa (continuous_kernel _ _ _) (continuous_kernel _ _ _) (continuous_kernel _ _ _)
    (kernel_int p hx.1 L) (kernel_int p hy.1 M) (kernel_int p hm.1 _)
    (kernel_pos _ _ _) (kernel_pos _ _ _) (kernel_pos _ _ _) ha hb hab
  intro z w
  rw [log_kernel,log_kernel,log_kernel]
  linarith only [den_convex hx hy ha hb hab z w,congrArg (fun u => u*log (√(2*π))) hab]

theorem increasing (hx : Domain p ξ L) (hξη : ξ < η) : F p ξ L < F p η L := by
  have hη := (domain_mono hx hξη.le).1
  rw [normalized p hx.1,normalized p hη]
  apply log_lt_log (Prekopa.mass_pos (continuous_kernel _ _ _) (kernel_int _ hx.1 _)
    (kernel_pos _ _ _))
  have h : 0 < ∫ z, kernel p η L z - kernel p ξ L z := by
    apply integral_pos_of_integrable_nonneg_nonzero (f:=fun z => kernel p η L z - kernel p ξ L z)
      ((continuous_kernel p η L).sub (continuous_kernel p ξ L))
      ((kernel_int p hη L).sub (kernel_int p hx.1 L)) _ (x:=1)
    · exact (sub_pos.mpr (one_div_lt_one_div_of_lt (mul_pos (by positivity) (den_pos p η L 1))
        (mul_lt_mul_of_pos_left (den_strict hx hξη one_ne_zero) (by positivity)))).ne'
    · intro z
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos (by positivity) (den_pos p η L z))
        (mul_le_mul_of_nonneg_left (den_mono hx hξη.le z) (by positivity)))
  rwa [integral_sub (kernel_int _ hη _) (kernel_int _ hx.1 _), sub_pos] at h

/-- With the second weight unmasked, the midpoint formula is the pair
minimum used by the site bounds. -/
theorem pair_eq (hp : p.c₂ = 0) (d L : ℝ) :
    B p d L = pair (fun y => exp L / (1+p.c₁*exp (-p.α₁*y^2))) d := by
  rw [B,← integral_const_mul,pair,← integral_add_right_eq_self
    (fun y => d^2 / ((exp L / (1+p.c₁*exp (-p.α₁*y^2)) * phi y)⁻¹ +
      (phi (y-d))⁻¹)) (d/2)]
  congr 1
  ext y
  rw [overlap_eq,div_eq_mul_inv (d^2),show y+d/2-d=y-d/2 by ring]
  simp only [leftDensity,rightDensity,ell,hp,zero_mul,add_zero,
    div_eq_mul_inv,inv_one,one_mul,mul_comm,mul_left_comm]

#print axioms concave
#print axioms increasing
#print axioms pair_eq
end AppendixB.Binary
