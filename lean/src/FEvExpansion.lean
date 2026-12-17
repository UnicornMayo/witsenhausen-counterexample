import FEvCoeff
import FEvDerivative
import EFitHeatCenter
import EFitHeatAtomic

/-! Appendix F.2. The two Gaussian tails, the polynomial correction and
the differentiated error refer to the actual receiver integrals in E. -/
noncomputable section
namespace AppendixF.Even
open Real MeasureTheory Set Filter Topology AppendixA AppendixE AppendixE.Series
open AppendixE.Series.Thermal
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def value (d L : ℝ) := ∫ y, End.Heat.w d L y
def tail (x : ℝ) := ∫ y in Ioi x, phi y

theorem value_eq (d L : ℝ) :
    value d L = exp (-(d^2)/8-L/2) * G d L := by
  have h := Fit.Heat.m0 d L
  simp only [Fit.Heat.m,pow_zero,one_mul,Fit.Heat.U,Fit.Heat.heat₀] at h
  simp_rw [value,h,G,Fit.Heat.kernel_eq,show -L/2-d^2/8= -(d^2)/8-L/2 by ring]

theorem atomic_eq {d : ℝ} (hd : 0 < d) (L : ℝ) :
    Price.atomic d L = d^2 * (value d L + deriv (value d) L) := by
  have h : value d = Fit.Heat.m d 0 := by
    funext u
    simp only [value,Fit.Heat.m,pow_zero,one_mul]
  rw [Fit.Heat.atomic,h,(Fit.Heat.recurrence hd L 0).deriv]
  norm_num
  field_simp
  ring

theorem residual_exact (t : ℝ) :
    |residual t| = exp (-3*|t|/2)/(1+exp (-|t|)) := by
  have ha : exp (-3*|t|/2) = lap (1/2) t ^ 3 := by
    rw [lap,←exp_nat_mul];congr 1;push_cast;ring
  have hb : exp (-|t|) = lap (1/2) t ^ 2 := by
    rw [lap,←exp_nat_mul];congr 1;push_cast;ring
  rw [Thermal.residual,abs_of_nonpos (sub_nonpos.mpr (lap_bound t)),lap_half,ha,hb]
  field_simp
  ring

theorem residual_even (t : ℝ) : residual (-t) = residual t := by
  rw [Thermal.residual,Thermal.residual,Space.K_neg,lap,lap,abs_neg]

theorem phi_scale {d : ℝ} (hd : 0 < d) (L : ℝ) :
    exp (-(d^2)/8-L/2)*phi (L/d) = phi (d/2+L/d) := by
  rw [phi,phi,←mul_div_assoc,←exp_add]
  congr 2
  field_simp
  ring

theorem correction_scaled {d : ℝ} (hd : 0 < d) (L : ℝ) (n : ℕ) :
    exp (-(d^2)/8-L/2) * approx d (L/d) 0 (2*n) / d =
      phi (d/2+L/d) * ∑ j ∈ Finset.range n, bCoeff j * H (2*j) (L/d) / d^(2*j+1) := by
  rw [correction_eq,correction,←mul_assoc,phi_scale hd, mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient,rem_even,pow_succ d (2*j),div_div]
  simp only [Nat.add_zero]

private theorem rearrange {d u v w r : ℝ} (hd : 0 < d)
    (hp : u*v=1) (hm : u*w=r) (x y z c : ℝ) :
    u*((z+d*w*y+d*v*x)/d) = x + r*y + u*c/d + u*((z-c)/d) := by
  field_simp
  linear_combination d*x*hp+d*y*hm

theorem expansion {d : ℝ} (hd : 0 < d) (L : ℝ) (n : ℕ) :
    value d L =
      tail (d/2+L/d) + exp (-L)*tail (d-(d/2+L/d)) +
      phi (d/2+L/d) * (∑ j ∈ Finset.range n, bCoeff j * H (2*j) (L/d) / d^(2*j+1)) +
      exp (-(d^2)/8-L/2)*error d n L := by
  have hp : exp (-(d^2)/8-L/2)*exp (d^2/8+1*L/2) = 1 := by
    rw [←exp_add,show -(d^2)/8-L/2+(d^2/8+1*L/2)=0 by ring,exp_zero]
  have hm : exp (-(d^2)/8-L/2)*exp (d^2/8+ -1*L/2) = exp (-L) := by
    rw [←exp_add];congr 1;ring
  rw [value_eq,G_integral hd,Thermal.split,flank_zero hd (by norm_num),
    flank_zero hd (by norm_num),←correction_scaled hd,error,tail,tail,
    show d-(d/2+L/d)=d/2+ -1*(L/d) by ring,one_mul (L/d)]
  exact rearrange hd hp hm _ _ _ _

#print axioms value_eq
#print axioms atomic_eq
#print axioms expansion
end AppendixF.Even
