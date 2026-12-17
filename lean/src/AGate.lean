import AElement
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace AppendixA.Gate
open Real Set
set_option maxHeartbeats 1800000

def L (y : ℝ) := 4.7-68/75*(y^2/2-1.5)
def B (y : ℝ) := 16-5/9*(y^2/2-1.5)*y
def D (y : ℝ) := -2*y*B y*L y - 2*(5/9)*(1.5*y^2-1.5)*L y + 3*(68/75)*y*B y
def f (y : ℝ) := exp (5-y^2)*(B y)^2/(L y)^3

lemma signs (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 0.63) :
    D (3.324-x) ≤ 0 ∧ 0 ≤ D (3.3241+x) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr h) hx
  have h₂ := mul_nonneg h₁ hx
  have h₃ := mul_nonneg h₂ hx
  have h₄ := mul_nonneg h₃ hx
  have h₅ := mul_nonneg h₄ hx
  unfold D L B
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hx,pow_nonneg hx 2,pow_nonneg hx 6,pow_nonneg hx 4]

lemma df (y : ℝ) (hy : 0 < L y) :
    HasDerivAt f (exp (5-y^2)*B y*D y/(L y)^4) y := by
  have v := hasDerivAt_id' y
  have s := (((v.pow 2).div_const 2).sub_const 1.5)
  have b := ((s.const_mul (5/9)).mul v).const_sub 16
  have l := (s.const_mul (68/75)).const_sub 4.7
  have l0 : L y ^ 3 ≠ 0 := by positivity
  refine (((((v.pow 2).const_sub 5).exp).mul (b.pow 2)).div (l.pow 3) l0).congr_deriv ?_
  apply (div_eq_div_iff (pow_ne_zero 2 l0) (pow_ne_zero 4 hy.ne')).mpr
  simp only [Pi.pow_apply,Pi.mul_apply]
  unfold D B L
  ring

lemma lanti {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) : L z ≤ L y := by
  unfold L; nlinarith
lemma banti {y z : ℝ} (hy : 2.7 ≤ y) (hyz : y ≤ z) : B z ≤ B y := by
  have hn : 0 ≤ y^2/2-1.5 := by nlinarith
  have hv := mul_le_mul (show y^2/2-1.5 ≤ z^2/2-1.5 by nlinarith) hyz
    (by linarith : 0 ≤ y) (by nlinarith : 0 ≤ z^2/2-1.5)
  unfold B; linarith only [hv]
lemma bpos {y : ℝ} (hy : 2.7 ≤ y) (hy' : y ≤ 3.7) : 0 < B y :=
  lt_of_lt_of_le (by norm_num [B]) (banti hy hy')

lemma mid {y : ℝ} (hy : 3.324 ≤ y) (hy' : y ≤ 3.3241) : 4/27 ≤ f y := by
  have he : (0.002354 : ℝ) ≤ exp (5-y^2) := by
    rw [show 5-y^2 = (11-y^2) + -(6*1) by ring,exp_add,exp_neg,← div_eq_mul_inv,
        le_div_iff₀ (exp_pos _)]
    rw [show (6:ℝ) * 1 = (↑(6:ℕ):ℝ) * 1 by norm_num,exp_nat_mul]
    have hw := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 6
    nlinarith only [hw,add_one_le_exp (11-y^2),
      show y^2 ≤ (3.3241:ℝ)^2 by nlinarith]
  have hl : 0 < L y := lt_of_lt_of_le (by norm_num [L]) (lanti (by linarith) hy')
  have hu : L y ≤ 1.052 := (lanti (by norm_num) hy).trans (by norm_num [L])
  have hb : 8.567 ≤ B y := le_trans (by norm_num [B]) (banti (by linarith) hy')
  rw [f,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hl.le hu 3, mul_le_mul he
    (pow_le_pow_left₀ (by norm_num) hb 2) (by norm_num) (exp_pos _).le]

lemma lower {y : ℝ} (hy : 2.7 ≤ y) (hl : 0 < L y) : 4/27 ≤ f y := by
  have hy' : y ≤ 3.7 := by unfold L at hl; nlinarith
  rcases le_total y 3.324 with h|h
  · have hp {x : ℝ} (hx : x ∈ Icc y 3.324) : 0 < L x :=
      lt_of_lt_of_le (by norm_num [L]) (lanti (by linarith [hx.1]) hx.2)
    have hm : AntitoneOn f (Icc y 3.324) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (df x (hp hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (df x (hp (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(df x (hp hx')).deriv]
        have hs := (signs (3.324-x) (by linarith [hx'.2]) (by linarith [hx'.1])).1
        rw [show (3.324:ℝ)-(3.324-x) = x by ring] at hs
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos _).le
            (bpos (hy.trans hx'.1) (by linarith [hx'.2])).le) hs) (by positivity)
    exact (mid le_rfl (by norm_num)).trans (hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h)
  rcases le_total y 3.3241 with h'|h'
  · exact mid h h'
  have hp {x : ℝ} (hx : x ∈ Icc 3.3241 y) : 0 < L x :=
    hl.trans_le (lanti (by linarith [hx.1]) hx.2)
  have hm : MonotoneOn f (Icc 3.3241 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (df x (hp hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (df x (hp (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(df x (hp hx')).deriv]
      have hs := (signs (x-3.3241) (by linarith [hx'.1]) (by linarith [hx'.2])).2
      rw [show (3.3241:ℝ)+(x-3.3241) = x by ring] at hs
      have hb := bpos (by linarith [hx'.1] : 2.7 ≤ x) (hx'.2.trans hy')
      positivity
  exact (mid (by norm_num) le_rfl).trans (hm (left_mem_Icc.mpr h') (right_mem_Icc.mpr h') h')

end AppendixA.Gate

namespace AppendixA
open Gate Real
theorem outer_gate {t y : ℝ} (ht : 0 < t) (hy : 7.5 ≤ y^2) (hy' : 0 < y)
    (hh : t*y ≤ 1) : 4.7-68/75*(y^2/2-1.5) ≤
      Real.exp (5-y^2)/t^2 + (16-5/9*(y^2/2-1.5)*y)*t := by
  change L y ≤ exp (5-y^2)/t^2 + B y*t
  have ha : 2.7 ≤ y := by nlinarith
  rcases le_or_gt (L y) 0 with hl|hl
  · have h : L y*y ≤ B y := by
      unfold L B
      linarith only [mul_nonneg (sq_nonneg (y-3.6)) (show 0 ≤ y+7.2 by linarith),ha]
    linarith only [mul_le_mul_of_nonpos_left hh hl,mul_le_mul_of_nonneg_right h ht.le,
      show 0 < exp (5-y^2)/t^2 by positivity]
  have hb := lower ha hl
  rw [f,le_div_iff₀ (by positivity)] at hb
  have hp : 0 < B y := bpos ha (by unfold L at hl; nlinarith)
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (B y)^2)
  linarith only [hb,mul_nonneg (sq_nonneg (3*B y*t-2*L y)) (show 0 ≤ 3*B y*t + L y by positivity)]
end AppendixA
