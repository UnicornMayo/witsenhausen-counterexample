import EFitCap

noncomputable section
namespace AppendixE.Fit.Pair
open Real Scalar Set
set_option maxHeartbeats 3400000
set_option maxRecDepth 7500

variable (P : Pair)
def Ω := 0.03/P.C
def Γ (b : ℝ) := b*(1+exp (-P.L))
def allowance (b : ℝ) := P.Γ b/P.C

theorem smul_pos {g t G a : ℝ} (hg : 0 ≤ g) (_hG : 0 ≤ G)
    (h : 1.254*g ≤ G*exp a) (ht : t ≤ (P.d/2)^2/2+P.L/2-a) :
    g*exp t ≤ G/P.C := by
  let u := (P.d/2)^2/2 + P.L/2
  have hc := P.Cpos
  rw [le_div_iff₀ hc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) hg) hc.le).trans
  rw [exp_sub]
  apply (mul_le_mul_iff_left₀ (exp_pos a)).mp
  rw [show g*(exp u/exp a)*P.C*exp a=P.C*exp u*g by field_simp]
  exact (mul_le_mul_of_nonneg_right P.Ccap hg).trans h

theorem radialCap {a₀ M n : ℝ} (hn : 0 ≤ n) (h : 1.254*n ≤ 0.03*exp (a₀^2/2-M/2))
    (hL : |P.L| ≤ M) :
    n*exp (a₀*(P.d/2-a₀)) ≤ P.Ω := by
  apply P.smul_pos hn (by norm_num) h
  linarith only [sq_nonneg (P.d/2-a₀),(abs_le.mp hL).1]

theorem axial {a₀ p v : ℝ} (hp : 0 ≤ p) (h : 1.254*p ≤ 0.03*exp (a₀^2/2))
    (hv : a₀*v ≤ P.L/2) :
    p*exp (a₀*(P.d/2-a₀+v)) ≤ P.Ω := by
  apply P.smul_pos hp (by norm_num) h
  linarith only [hv,sq_nonneg (P.d/2-a₀)]

theorem side {a₀ k b v : ℝ} (_ha : 0 ≤ a₀) (_h : a₀ ≤ P.d/2)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hc : 1.254*k ≤ 2*b*exp (a₀^2/2))
    (hv : |a₀*v| ≤ |P.L/2|) :
    R2 k a₀ (P.d/2) v ≤ P.allowance b := by
  have ht : k*exp (a₀*(P.d/2-a₀)+P.L/2) ≤ 2*b/P.C := by
    apply P.smul_pos hk (by positivity) hc
    linarith only [sq_nonneg (P.d/2-a₀)]
  have hs : k*(1+a₀*(P.d/2-a₀)) ≤ 2*b/P.C * exp (-(P.L/2)) := by
    have hz := mul_le_mul_of_nonneg_right ht (exp_pos (-(P.L/2))).le
    rw [mul_assoc k,←exp_add,add_neg_cancel_right] at hz
    exact le_trans (mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) hk) hz
  have hx := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,sq_abs] at hx
  have hh : 1+(a₀*v)^2/2+(a₀*v)^4/24 ≤ cosh (P.L/2) := by
    apply le_trans _ (cosh4 _)
    linarith only [hx,pow_le_pow_left₀ (sq_nonneg _) hx 2]
  unfold R2
  apply le_trans (mul_le_mul hs hh (by positivity) (by have := P.Cpos; positivity))
  rw [cosh_eq,allowance,Γ]
  rw [show (2*b/P.C)*exp (-(P.L/2))*((exp (P.L/2)+exp (-(P.L/2)))/2) =
    b*(exp (-(P.L/2))*exp (P.L/2)+exp (-(P.L/2))*exp (-(P.L/2)))/P.C by ring]
  rw [←exp_add,←exp_add,neg_add_cancel,exp_zero,show -(P.L/2)+-(P.L/2) = -P.L by ring]

variable {P} {B a₀ M w : ℝ}
theorem param (hb : B ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a₀) (hd : a₀ ≤ P.d/2)
    (hL : |P.L| ≤ M) (hw : 0 ≤ w) (hm : M ≤ 2*a₀*w) :
    |B*P.slope| ≤ w ∧ |a₀*(B*P.slope)| ≤ |P.L/2| ∧ (0 < B*P.slope → a₀*(B*P.slope) ≤ P.L/2) := by
  have hbn := hb.1
  have he : |B*P.slope| ≤ |P.L|/P.d := by
    rw [slope,abs_mul,abs_div,abs_of_nonneg hbn,abs_of_pos P.pd]
    exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) P.pd.le) hb.2
  have hh : |a₀*(B*P.slope)| ≤ |P.L/2| := by
    rw [abs_mul,abs_of_nonneg ha,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul_of_nonneg_left he ha).trans
    rw [←mul_div_assoc,div_le_div_iff₀ P.pd (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg P.L)]
  refine ⟨he.trans ((div_le_iff₀ P.pd).mpr (by linarith only [hL,hm,mul_le_mul_of_nonneg_right hd hw])),hh,?_⟩
  intro hv
  have hl : 0 < P.L := by
    by_contra! hn
    exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos hbn (div_nonpos_of_nonpos_of_nonneg hn P.pd.le))
  rw [abs_of_pos (half_pos hl)] at hh
  exact (le_abs_self _).trans hh

end AppendixE.Fit.Pair
