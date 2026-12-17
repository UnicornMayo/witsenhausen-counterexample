import MBridgeBinaryBConvexBase

/-!
For u ≥ z²/(2ξ), completion of a square controls each correction by
the Gaussian term from the opposite side. The tangent inequality for exp
then gives strict increase in u, including equality in a domain constraint.
-/
noncomputable section
namespace AppendixB.Binary
open Real
variable {p : Params} {c α ξ η L z u v : ℝ}

theorem exponent_bound (hξ : 0 < ξ) (hα : 0 < α) (hu : z^2/(2*ξ) ≤ u) :
    z + -α*(2*u+z+ξ/4) ≤ -(2*α-1)*ξ/(4*α) := by
  apply le_trans (b := z + -α*(2*(z^2/(2*ξ))+z+ξ/4))
  · linarith only [mul_le_mul_of_nonneg_left hu hα.le]
  apply sub_nonneg.mp
  apply le_trans (show 0 ≤ (2*α*z-(1-α)*ξ)^2 / (4*α*ξ) by positivity)
  apply le_of_eq
  field_simp
  ring

/-- For side one, x and y are the exponents of A₁ and A₂. For side two,
exchange x and y and reverse the sign of z. -/
theorem correction_bound (hc : 0 ≤ c) (hα : 0 < α) (hξ : 0 < ξ)
    (hu : z^2/(2*ξ) ≤ u) (hs : side c α ξ L) {x y : ℝ} (hxy : x = y+z+L) :
    (2*α-1) * (exp x * (c * exp (-α*(2*u+z+ξ/4)))) ≤ exp y := by
  by_cases hk : 2*α-1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hk (by positivity)).trans (exp_pos y).le
  have hh : 0 ≤ 2*α-1 := le_of_not_ge hk
  calc
    _ = exp y * ((2*α-1) * (c * exp (z + -α*(2*u+z+ξ/4))) * exp L) := by
      rw [hxy,exp_add,exp_add,exp_add]
      ring
    _ ≤ exp y * ((2*α-1) * (c * exp (-(2*α-1)*ξ/(4*α))) * exp L) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (exponent_bound hξ hα hu)) hc) hh) (exp_pos _).le) (exp_pos _).le
    _ ≤ exp y := mul_le_of_le_one_right (exp_pos _).le hs

private theorem tangent {A B κ t : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hk : κ*B ≤ A) (ht : 0 < t) :
    A + B < A*exp t + B*exp (-κ*t) := by
  linarith only [mul_lt_mul_of_pos_left (add_one_lt_exp ht.ne') hA,
    mul_le_mul_of_nonneg_left (add_one_le_exp (-κ*t)) hB,
    mul_le_mul_of_nonneg_right hk ht.le]

private theorem move (x c α y t : ℝ) :
    exp (x+t) * (1+c*exp (-α*(y+2*t))) =
    exp x * exp t + exp x * (c * exp (-α*y)) * exp (-(2*α-1)*t) := by
  rw [exp_add,show -α*(y+2*t) = -α*y + -α*(2*t) by ring,exp_add,
    show -(2*α-1)*t = t + -α*(2*t) by ring,exp_add]
  ring

theorem raw_strict (hx : Domain p ξ L) (hu : z^2/(2*ξ) ≤ u) (hv : u < v) :
    raw p ξ L z u < raw p ξ L z v := by
  have h₁ := correction_bound p.hc₁ p.hα₁ hx.1 hu hx.2.1
    (x:=u+z/2-L) (y:=u-z/2) (by ring)
  have h₂ := correction_bound p.hc₂ p.hα₂ hx.1
    (z:=-z) (u:=u) (by simpa only [neg_sq] using hu) hx.2.2
    (x:=u-z/2) (y:=u+z/2-L) (by ring)
  rw [← sub_eq_add_neg] at h₂
  have hc₁ := p.hc₁
  have hc₂ := p.hc₂
  have ht := sub_pos.mpr hv
  have e₁ := tangent (exp_pos _) (by positivity) h₁ ht
  have e₂ := tangent (exp_pos _) (by positivity) h₂ ht
  unfold raw
  rw [show v+z/2-L = u+z/2-L+(v-u) by ring,
    show 2*v+z+ξ/4 = (2*u+z+ξ/4)+2*(v-u) by ring,move,
    show v-z/2 = u-z/2+(v-u) by ring,
    show 2*v-z+ξ/4 = (2*u-z+ξ/4)+2*(v-u) by ring,move]
  linarith only [e₁,e₂]

theorem raw_mono (hx : Domain p ξ L) (hu : z^2/(2*ξ) ≤ u) (hv : u ≤ v) :
    raw p ξ L z u ≤ raw p ξ L z v := by
  rcases hv.eq_or_lt with rfl|h
  · exact le_rfl
  exact (raw_strict hx hu h).le

theorem raw_anti (p : Params) (hξη : ξ ≤ η) (L z u : ℝ) :
    raw p η L z u ≤ raw p ξ L z u := by
  have ha := p.hα₁
  have hb := p.hα₂
  have h₁ : -p.α₁ * (2*u+z+η/4) ≤ -p.α₁ * (2*u+z+ξ/4) := by
    linarith only [mul_le_mul_of_nonneg_left hξη ha.le]
  have h₂ : -p.α₂ * (2*u-z+η/4) ≤ -p.α₂ * (2*u-z+ξ/4) := by
    linarith only [mul_le_mul_of_nonneg_left hξη hb.le]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) p.hc₁) 1) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) p.hc₂) 1) (exp_pos _).le)

#print axioms raw_strict
#print axioms raw_anti
end AppendixB.Binary
