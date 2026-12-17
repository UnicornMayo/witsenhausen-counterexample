import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise estimates for Corollary 5.4. The receiver error is bounded
by both the constant and the affine test, with a shared excess term. -/
namespace MainPaper.Stop

theorem affine_point {a α k p h w t x e r B : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hk : 0 < k) (hw : 0 ≤ w) (hw' : w ≤ α)
    (he : p ≤ e) (hb : p+α*(h-t) ≤ B/k) (hc : B ≤ r + k*e) :
    p + w*(h-x) - w^2/(4*a) ≤ (a*(t-x)^2 + e) + w*r/(α*k) := by
  have hmix : p + w*(h-t) ≤ e + w*r/(α*k) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (mul_pos hα hk)]
    rw [le_div_iff₀ hk] at hb
    linarith only [mul_le_mul_of_nonneg_left (hb.trans hc) hw,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hw') hk.le) (sub_nonneg.mpr he)]
  have hsq : w*(t-x) - w^2/(4*a) ≤ a*(t-x)^2 := by
    rw [sub_le_comm, le_div_iff₀ (mul_pos (by norm_num) ha)]
    linarith only [sq_nonneg (2*a*(t-x) - w)]
  linarith only [hmix, hsq]

theorem quadratic_weight {a : ℝ} (ha : 0 < a) (p h x : ℝ) :
    p + (2*a*max (h-x) 0)*(h-x) - (2*a*max (h-x) 0)^2/(4*a) =
      p + a*max (h-x) 0^2 := by
  rcases le_total (h-x) 0 with hx | hx
  · simp [max_eq_right hx]
  rw [max_eq_left hx]
  have h4 : 4*a ≠ 0 := (mul_pos (by norm_num) ha).ne'
  apply mul_right_cancel₀ h4
  rw [sub_mul, div_mul_cancel₀ _ h4]
  ring

#print axioms affine_point
#print axioms quadratic_weight
end MainPaper.Stop
