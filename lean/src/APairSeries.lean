import ABase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace AppendixA.Pair
open Real Set
set_option maxHeartbeats 800000

theorem grows {a h : ℝ} (f : ℝ → ℝ) (hh : a ≤ h)
    (hi : 0 ≤ f a)
    (hf : ∀ x : ℝ, a ≤ x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    0 ≤ f h := by
  have H (x : ℝ) (hx : a ≤ x) : HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
    obtain ⟨d,hd,he⟩ := hf x hx
    rw [hd.deriv]
    exact ⟨hd,he⟩
  have g := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (show ContinuousOn f (Ici a) from fun x hx => (H x hx).1.continuousAt.continuousWithinAt)
    (f' := deriv f)
    (fun x hx => (H x (interior_subset hx)).1.hasDerivWithinAt)
    (fun x hx => (H x (interior_subset hx)).2)
  exact hi.trans (g (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh)

theorem C2 {h : ℝ} (hh : 0 ≤ h) : 0 ≤ cosh h - 1 - h^2/2 := by
  apply grows (fun x => cosh x - 1 - x^2/2) hh (by simp)
  intro x hx
  refine ⟨_, ((hasDerivAt_cosh x).sub_const 1).sub (((hasDerivAt_id' x).pow 2).div_const 2), ?_⟩
  simpa using sub_nonneg.mpr (self_le_sinh_iff.mpr hx)

theorem S3 {h : ℝ} (hh : 0 ≤ h) : 0 ≤ sinh h - h - h^3/6 := by
  apply grows (fun x => sinh x - x - x^3/6) hh (by simp)
  intro x hx
  refine ⟨_, ((hasDerivAt_sinh x).sub (hasDerivAt_id' x)).sub
    (((hasDerivAt_id' x).pow 3).div_const 6), ?_⟩
  norm_num
  linarith [C2 hx]

theorem C4 {h : ℝ} (hh : 0 ≤ h) : 0 ≤ cosh h - 1 - h^2/2 - h^4/24 := by
  apply grows (fun x => cosh x - 1 - x^2/2 - x^4/24) hh (by simp)
  intro x hx
  refine ⟨_, (((hasDerivAt_cosh x).sub_const 1).sub (((hasDerivAt_id' x).pow 2).div_const 2)).sub
    (((hasDerivAt_id' x).pow 4).div_const 24), ?_⟩
  norm_num
  linarith [S3 hx]

theorem derivC {h : ℝ} (hh : 0 ≤ h) : 0 ≤ h*cosh h - sinh h - h^3/3 := by
  apply grows (fun x => x*cosh x - sinh x - x^3/3) hh (by simp)
  intro x hx
  refine ⟨_, (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).sub
    (((hasDerivAt_id' x).pow 3).div_const 3), ?_⟩
  norm_num
  linarith [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hx) hx]

theorem gap4 {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h*sinh h - 2*(cosh h - 1) - h^4/12 := by
  apply grows (fun x => x*sinh x - 2*(cosh x - 1) - x^4/12) hh (by simp)
  intro x hx
  refine ⟨_, (((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub
    (((hasDerivAt_cosh x).sub_const 1).const_mul 2)).sub
    (((hasDerivAt_id' x).pow 4).div_const 12), ?_⟩
  norm_num
  linarith [derivC hx]

theorem gap5 {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h*cosh h - 3*sinh h + 2*h - h^5/60 := by
  apply grows (fun x => x*cosh x - 3*sinh x + 2*x - x^5/60) hh (by simp)
  intro x hx
  refine ⟨_, ((((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub
    ((hasDerivAt_sinh x).const_mul 3)).add ((hasDerivAt_id' x).const_mul 2)).sub
    (((hasDerivAt_id' x).pow 5).div_const 60), ?_⟩
  norm_num
  linarith [gap4 hx]

theorem x2bound {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h^2/2*cosh h - h*sinh h + (cosh h - 1) := by
  apply grows (fun x => x^2/2*cosh x - x*sinh x + (cosh x - 1)) hh (by simp)
  intro x hx
  refine ⟨_, (((((hasDerivAt_id' x).pow 2).div_const 2).mul (hasDerivAt_cosh x)).sub
    ((hasDerivAt_id' x).mul (hasDerivAt_sinh x))).add ((hasDerivAt_cosh x).sub_const 1), ?_⟩
  norm_num
  linarith [mul_nonneg (sq_nonneg x) (sinh_nonneg_iff.mpr hx)]

theorem coth_pre {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h/3*(cosh h - 1) + (2+h^2/6)*sinh h - sinh h - h*cosh h := by
  apply grows (fun x => x/3*(cosh x - 1) + (2+x^2/6)*sinh x - sinh x - x*cosh x) hh (by simp)
  intro x hx
  refine ⟨_, (((((hasDerivAt_id' x).div_const 3).mul ((hasDerivAt_cosh x).sub_const 1)).add
    (((((hasDerivAt_id' x).pow 2).div_const 6).const_add 2).mul
     (hasDerivAt_sinh x))).sub (hasDerivAt_sinh x)).sub
     ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)), ?_⟩
  norm_num
  linarith [x2bound hx]

theorem coth {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ (2+h^2/6)*(cosh h-1)-h*sinh h := by
  apply grows (fun x => (2+x^2/6)*(cosh x-1)-x*sinh x) hh (by simp)
  intro x hx
  refine ⟨_, (((((hasDerivAt_id' x).pow 2).div_const 6).const_add 2).mul
    ((hasDerivAt_cosh x).sub_const 1)).sub ((hasDerivAt_id' x).mul (hasDerivAt_sinh x)), ?_⟩
  norm_num
  linarith [coth_pre hx]

theorem C_upper' {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h - sinh h + h/6*(cosh h-1)+h^2/12*sinh h := by
  apply grows (fun x => x - sinh x + x/6*(cosh x-1)+x^2/12*sinh x) hh (by simp)
  intro x hx
  refine ⟨_, (((hasDerivAt_id' x).sub (hasDerivAt_sinh x)).add
    (((hasDerivAt_id' x).div_const 6).mul ((hasDerivAt_cosh x).sub_const 1))).add
    ((((hasDerivAt_id' x).pow 2).div_const 12).mul (hasDerivAt_sinh x)), ?_⟩
  norm_num
  linarith [x2bound hx, gap4 hx, pow_nonneg hx 4]

theorem C_upper {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h^2/2 - (cosh h-1) + h^2/12*(cosh h-1) := by
  apply grows (fun x => x^2/2 - (cosh x-1) + x^2/12*(cosh x-1)) hh (by simp)
  intro x hx
  refine ⟨_, ((((hasDerivAt_id' x).pow 2).div_const 2).sub ((hasDerivAt_cosh x).sub_const 1)).add
    ((((hasDerivAt_id' x).pow 2).div_const 12).mul ((hasDerivAt_cosh x).sub_const 1)), ?_⟩
  norm_num
  linarith [C_upper' hx]

theorem H_small {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) :
    h^2/7*(cosh h-1) ≤ h*sinh h - 2*(cosh h - 1) := by
  have h2 : h^2 ≤ 1 := by nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (one_le_cosh h))
  have hb : cosh h - 1 ≤ 7/12*h^2 := by linarith [C_upper hh,sq_nonneg h]
  linarith [gap4 hh,mul_le_mul_of_nonneg_left hb (sq_nonneg h)]

theorem H_large {h : ℝ} (hh : 1 ≤ h) :
    1/7*(cosh h-1) ≤ h*sinh h - 2*(cosh h - 1) := by
  have hj : ∀ x : ℝ, 1 ≤ x → 0 ≤ 7*x*cosh x-8*sinh x := by
    intro x hx
    apply grows (fun y => 7*y*cosh y-8*sinh y) hx
    · have hs : sinh 1 ≤ 2 := by
        rw [sinh_eq]
        linarith [exp_pos (-1),exp_one_lt_three]
      linarith [derivC (h:=1) (by norm_num)]
    intro y hy
    refine ⟨_, (((hasDerivAt_id' y).const_mul 7).mul (hasDerivAt_cosh y)).sub
      ((hasDerivAt_sinh y).const_mul 8), ?_⟩
    have hy' : 0 ≤ y := by linarith
    have h1 : cosh y ≤ sinh y + 1 := by
      linarith [cosh_sub_sinh y,exp_monotone (show -y ≤ 0 by linarith),exp_zero]
    linarith [mul_le_mul_of_nonneg_right hy (sinh_nonneg_iff.mpr hy'),self_le_sinh_iff.mpr hy']
  suffices 0 ≤ 7*h*sinh h-15*(cosh h-1) by linarith
  apply grows (fun x => 7*x*sinh x-15*(cosh x-1)) hh
  · linarith [H_small (h:=1) (by norm_num) le_rfl]
  intro x hx
  refine ⟨_, (((hasDerivAt_id' x).const_mul 7).mul (hasDerivAt_sinh x)).sub
    (((hasDerivAt_cosh x).sub_const 1).const_mul 15), ?_⟩
  linarith [hj x hx]

theorem exp_floor {h q : ℝ} (hh : 0 ≤ h) (hq : 8*q ≤ h^2) : 1-h ≤ exp (-h-q) := by
  have h1 : 0 ≤ 1-(1-h)*exp (h+h^2/8) := by
    apply grows (fun x => 1-(1-x)*exp (x+x^2/8)) hh (by simp)
    intro x hx
    refine ⟨_, ((((hasDerivAt_id' x).const_sub 1).mul
      ((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const 8)).exp).const_sub 1), ?_⟩
    norm_num
    linarith [mul_nonneg hx (exp_pos (x+x^2/8)).le,mul_nonneg (sq_nonneg x) (exp_pos (x+x^2/8)).le]
  apply le_trans _ (exp_monotone (show -(h+h^2/8) ≤ -h-q by linarith))
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  linarith

end AppendixA.Pair
