import MBridgeBinaryBConvexMono
import MBridgeBinaryBConvexLog

/-! Binary comparison after the substitution u = z²/(2ξ). -/
noncomputable section
namespace AppendixB.Binary
open Real
variable {p : Params} {ξ η L M a b z : ℝ}

theorem den_mono (hx : Domain p ξ L) (hξη : ξ ≤ η) (z : ℝ) :
    den p η L z ≤ den p ξ L z := by
  have hs : z^2/(2*η) ≤ z^2/(2*ξ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [hx.1]) (by linarith)
  exact (raw_mono (domain_mono hx hξη) le_rfl hs).trans (raw_anti p hξη _ _ _)

theorem den_strict (hx : Domain p ξ L) (hξη : ξ < η) (hz : z ≠ 0) :
    den p η L z < den p ξ L z := by
  have hs : z^2/(2*η) < z^2/(2*ξ) :=
    div_lt_div_of_pos_left (sq_pos_of_ne_zero hz) (by linarith [hx.1]) (by linarith)
  exact (raw_strict (domain_mono hx hξη.le) le_rfl hs).trans_le (raw_anti p hξη.le _ _ _)

/-- The denominator is jointly log convex in ξ, L and z. -/
theorem den_convex (hx : Domain p ξ L) (hy : Domain p η M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (z w : ℝ) :
    log (den p (a*ξ+b*η) (a*L+b*M) (a*z+b*w)) ≤
      a * log (den p ξ L z) + b * log (den p η M w) := by
  have hm := domain_convex hx hy ha hb hab
  have hs := perspective_convex hx.1 hy.1 ha hb hab z w
  apply le_trans (log_le_log (den_pos _ _ _ _) (raw_mono hm le_rfl hs))
  exact raw_convex p ha hb hab _ _ _ _ _ _ _ _

#print axioms den_mono
#print axioms den_strict
#print axioms den_convex
end AppendixB.Binary
