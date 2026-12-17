import CSeries

/-! A Gaussian cutoff removes the polynomial decay assumption in the
auxiliary Poisson proof. On the real axis we only need boundedness. -/
noncomputable section
namespace GridTransfer
open Real MeasureTheory Filter Topology
set_option maxHeartbeats 1700000

structure Relative where
  B : ℝ
  nonneg : 0 ≤ B
  t : ℝ
  ht : 0 < t
  f : ℝ → ℝ
  F : ℂ → ℂ
  real : ∀ x : ℝ, F x = (f x : ℂ)
  pos : ∀ x, 0 ≤ f x
  diff : ∀ z, |z.im| ≤ t → DifferentiableAt ℂ F z
  major : ∀ z, |z.im| ≤ t → ‖F z‖ ≤ B*f z.re
  bounded : ∃ A : ℝ, 0 < A ∧ ∀ x, f x ≤ A
  int : Integrable f

namespace Relative
variable (p : Relative) {h ε : ℝ}

lemma stay (hh : 0 < h) {z : ℂ} (hz : |z.im| ≤ p.t/h) :
    |((h:ℂ)*z).im| ≤ p.t := by
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    abs_mul,abs_of_pos hh]
  rwa [mul_comm,← le_div_iff₀ hh]

lemma gauss_norm (z : ℂ) :
    ‖Complex.exp (-(ε:ℂ)*z^2)‖ = exp (ε*z.im^2)*exp (-ε*z.re^2) := by
  rw [Complex.norm_exp,← exp_add]
  congr 1
  simp only [sq,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma gauss_le (he : 0 < ε) (x : ℝ) :
    exp (-ε*x^2) ≤ (1+1/ε)/(1+x^2) := by
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (ε*x^2))
    (show 0 ≤ 1+1/ε by positivity)
  refine le_trans ?_ h
  field_simp
  nlinarith [sq_nonneg (ε*x)]

def cut (hh : 0 < h) (he : 0 < ε) : Strip where
  B := p.B*exp (ε*(p.t/h)^2)
  nonneg := mul_nonneg p.nonneg (exp_pos _).le
  R := p.t/h
  Rpos := div_pos p.ht hh
  f := fun x => p.f (h*x)*exp (-ε*x^2)
  F := fun z => p.F (h*z)*Complex.exp (-(ε:ℂ)*z^2)
  real := by
    intro x
    rw [← Complex.ofReal_mul,p.real]
    push_cast
    rfl
  pos x := mul_nonneg (p.pos _) (exp_pos _).le
  diff z hz := DifferentiableAt.mul ((p.diff _ (p.stay hh hz)).comp z
    (show DifferentiableAt ℂ (fun w : ℂ => h*w) z by fun_prop)) (by fun_prop)
  major z hz := by
    rw [norm_mul,gauss_norm]
    have hb := p.major _ (p.stay hh hz)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hb
    have hd := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hd
    have h1 := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (exp_pos (ε*z.im^2)).le (exp_pos (-ε*z.re^2)).le)
    refine h1.trans ?_
    rw [mul_mul_mul_comm p.B]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd he.le)) p.nonneg)
      (mul_nonneg (p.pos _) (exp_pos _).le)
  decay := by
    obtain ⟨A,hA,ha⟩ := p.bounded
    refine ⟨A*(1+1/ε),by positivity,fun x => ?_⟩
    rw [mul_div_assoc]
    exact mul_le_mul (ha _) (gauss_le he x) (exp_pos _).le hA.le

lemma cut_le (hh : 0 < h) (he : 0 < ε) :
    (∫ x, (p.cut hh he).f x) ≤ h⁻¹*(∫ x, p.f x) := by
  have hi := (integrable_comp_mul_left_iff p.f hh.ne').mpr p.int
  refine (integral_mono (p.cut hh he).integrable hi ?_).trans_eq ?_
  · intro x
    exact mul_le_of_le_one_right (p.pos _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (sq_nonneg x)))
  rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),smul_eq_mul]
end Relative
end GridTransfer
