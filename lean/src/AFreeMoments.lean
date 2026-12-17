import ABase
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
namespace AppendixA.Free
open Real MeasureTheory Filter Topology
set_option maxHeartbeats 1400000

def basis (n : ℕ) (y : ℝ) := y^n*phi y

theorem integ (n : ℕ) : Integrable (basis n) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
    (show (-1:ℝ)<(n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  simp_rw [rpow_natCast] at h
  apply (h.div_const (√(2*π))).congr
  filter_upwards with y
  simp only [basis,phi,show -(1/2:ℝ)*y^2=-(y^2)/2 by ring]
  ring

theorem vanish (n : ℕ) : Tendsto (basis n) (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0:ℝ)<1/2) (n:ℝ)
  simp_rw [rpow_natCast] at h
  refine squeeze_zero_norm' (a:=fun y => |y|^n*exp (-(1/2)*y^2)/√(2*π)) ?_
    (by simpa using h.div_const (√(2*π)))
  filter_upwards with y
  simp only [basis,phi,norm_eq_abs,abs_mul,abs_pow,abs_div,abs_of_pos (exp_pos _),
    abs_of_pos (by positivity : 0 < √(2*π)),show -(1/2:ℝ)*y^2=-(y^2)/2 by ring]
  exact le_of_eq (by ring)

theorem dphi (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  have h := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).div_const (√(2*π))
  convert h using 1 <;> try rfl
  unfold phi
  norm_num
  ring

theorem recur (n : ℕ) :
    (∫ y, basis (n+2) y) = ((n:ℝ)+1)*(∫ y, basis n y) := by
  have hd (x : ℝ) : HasDerivAt (basis (n+1))
      (((n:ℝ)+1)*basis n x-basis (n+2) x) x := by
    have h := ((hasDerivAt_id' x).pow (n+1)).mul (dphi x)
    convert h using 1 <;> try rfl
    simp [basis,pow_succ]
    ring
  have he := integral_of_hasDerivAt_of_tendsto (f:=basis (n+1))
    (f':=fun y => ((n:ℝ)+1)*basis n y-basis (n+2) y) hd
    (((integ n).const_mul _).sub (integ (n+2)))
    ((vanish (n+1)).mono_left atBot_le_cocompact)
    ((vanish (n+1)).mono_left atTop_le_cocompact)
  rw [integral_sub ((integ n).const_mul _) (integ (n+2)),integral_const_mul] at he
  linarith

theorem mass : (∫ y, basis 0 y) = 1 := by
  simp only [basis,phi,pow_zero,one_mul,show ∀ y : ℝ, -(y^2)/2 = -(1/2)*y^2 by intro; ring]
  rw [integral_div,integral_gaussian,show π/(1/2:ℝ)=2*π by ring,div_self (by positivity)]

theorem mean : (∫ y, basis 1 y) = 0 := by
  have h := integral_neg_eq_self (basis 1) volume
  have hq (y : ℝ) : basis 1 (-y) = -basis 1 y := by simp [basis,phi]
  simp_rw [hq] at h
  rw [integral_neg] at h
  linarith

def quartic (a b c d e x : ℝ) := a+b*x+c*x^2+d*x^3+e*x^4

theorem centered (a b c d e : ℝ) :
    Integrable (fun x => quartic a b c d e x * phi x) volume ∧
    (∫ x, quartic a b c d e x * phi x) = a+c+3*e := by
  have h (x : ℝ) : quartic a b c d e x * phi x =
      a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x := by
    unfold basis quartic; ring
  have ha := (integ 0).const_mul a
  have hb := (integ 1).const_mul b
  have hc := (integ 2).const_mul c
  have hd := (integ 3).const_mul d
  have he := (integ 4).const_mul e
  simp_rw [h]
  refine ⟨(((ha.add hb).add hc).add hd).add he,?_⟩
  have h2a : Integrable (fun x => a*basis 0 x+b*basis 1 x) volume := ha.add hb
  have h3a : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x) volume := h2a.add hc
  have h4a : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x) volume := h3a.add hd
  rw [integral_add h4a he, integral_add h3a hd, integral_add h2a hc,integral_add ha hb]
  simp only [integral_const_mul]
  have h2 : (∫ y, basis 2 y) = 1 := by simpa [mass] using recur 0
  have h3 : (∫ y, basis 3 y) = 0 := by simpa [mean] using recur 1
  have h4 : (∫ y, basis 4 y) = 3 := by have hz := recur 2; norm_num [h2] at hz; exact hz
  rw [mass,mean,h2,h3,h4]
  ring

def eval (a b c d e m : ℝ) := quartic a b c d e m + (c+3*d*m+6*e*m^2)+3*e

theorem shifted (a b c d e m : ℝ) :
    Integrable (fun x => quartic a b c d e x * phi (x-m)) volume ∧
    (∫ x, quartic a b c d e x * phi (x-m)) = eval a b c d e m := by
  let Q := quartic (quartic a b c d e m) (b+2*c*m+3*d*m^2+4*e*m^3)
    (c+3*d*m+6*e*m^2) (d+4*e*m) e
  have hx (x : ℝ) : quartic a b c d e x = Q (x-m) := by unfold Q quartic; ring
  have hh : Integrable (fun y => Q y * phi y) volume ∧
      (∫ y, Q y * phi y) = eval a b c d e m := centered _ _ _ _ _
  have he := integral_sub_right_eq_self (fun y => Q y * phi y) m (μ:=volume)
  simp_rw [hx]
  exact ⟨hh.1.comp_sub_right m,he.trans hh.2⟩
end AppendixA.Free
