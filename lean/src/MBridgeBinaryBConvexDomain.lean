import MBridgeBinaryBConvexBase

/-! The binary comparison domain is convex and is closed under increases
of the squared separation. The perspective is convex on the same domain. -/
noncomputable section
namespace AppendixB.Binary
open Real Set
variable {p : Params} {c α ξ η L M a b : ℝ}

theorem exp_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (x y : ℝ) :
    exp (a*x+b*y) ≤ a*exp x+b*exp y :=
  convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

theorem side_small (hc : 0 ≤ c) (hα : α ≤ 1/2) (ξ s : ℝ) : side c α ξ s :=
  le_trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*α-1 ≤ 0) (mul_nonneg hc (exp_pos _).le))
    (exp_pos _).le) zero_le_one

theorem side_iff : side c α ξ L ↔ (2*α-1)*c * exp (-(2*α-1)*ξ/(4*α)+L) ≤ 1 := by
  rw [side,exp_add]
  simp only [mul_assoc]

theorem side_mono (hc : 0 ≤ c) (hx : side c α ξ L) (hξη : ξ ≤ η) : side c α η L := by
  by_cases hα : α ≤ 1/2
  · exact side_small hc hα _ _
  have h : 0 ≤ 2*α-1 := by linarith
  apply side_iff.mpr
  apply le_trans _ (side_iff.mp hx)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hξη (neg_nonpos.mpr h))
      (by linarith)) _)) (mul_nonneg h hc)

theorem side_convex (hc : 0 ≤ c) (hx : side c α ξ L) (hy : side c α η M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    side c α (a*ξ+b*η) (a*L+b*M) := by
  by_cases hα : α ≤ 1/2
  · exact side_small hc hα _ _
  have h : 0 ≤ 2*α-1 := by linarith
  apply side_iff.mpr
  rw [show -(2*α-1)*(a*ξ+b*η)/(4*α)+(a*L+b*M) =
    a*(-(2*α-1)*ξ/(4*α)+L) + b*(-(2*α-1)*η/(4*α)+M) by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_mix ha hb hab _ _) (mul_nonneg h hc))
  linarith only [mul_le_mul_of_nonneg_left (side_iff.mp hx) ha,
    mul_le_mul_of_nonneg_left (side_iff.mp hy) hb,hab]

theorem domain_mono (hx : Domain p ξ L) (hξη : ξ ≤ η) : Domain p η L :=
  ⟨hx.1.trans_le hξη,side_mono p.hc₁ hx.2.1 hξη,side_mono p.hc₂ hx.2.2 hξη⟩

theorem mix_pos (hx : 0 < ξ) (hy : 0 < η) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    0 < a*ξ+b*η := by
  rcases ha.eq_or_lt with h|h
  · have : b = 1 := by linarith
    simpa [← h,this] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

theorem domain_convex (hx : Domain p ξ L) (hy : Domain p η M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Domain p (a*ξ+b*η) (a*L+b*M) := by
  refine ⟨mix_pos hx.1 hy.1 ha hb hab,?_,side_convex p.hc₂ hx.2.2 hy.2.2 ha hb hab⟩
  rw [show -(a*L+b*M) = a*(-L)+b*(-M) by ring]
  exact side_convex p.hc₁ hx.2.1 hy.2.1 ha hb hab

theorem perspective_convex (hx : 0 < ξ) (hy : 0 < η)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (z w : ℝ) :
    (a*z+b*w)^2/(2*(a*ξ+b*η)) ≤ a*(z^2/(2*ξ))+b*(w^2/(2*η)) := by
  have h := mix_pos hx hy ha hb hab
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*ξ*η*(a*ξ+b*η))
  apply le_trans (show 0 ≤ a*b*(η*z-ξ*w)^2 by positivity)
  apply le_of_eq
  field_simp
  ring

#print axioms domain_mono
#print axioms domain_convex
#print axioms perspective_convex
end AppendixB.Binary
