import EOddsMajorant

/-! Rational endpoint tests for the upper envelopes. -/
noncomputable section
namespace AppendixE.Odds
open Real Set
set_option maxHeartbeats 1700000

variable {x y t i j v a b h k m n p q u P Q r s z : ℝ}

theorem major_test (ht : Box y i a b h k) (hx : Box x v m n p q) (hy : -t = y)
    (ha : 0 ≤ a) (h₁ : (2*x*i-i^2)/25+3*(x-t)*h ≤ z)
    (h₂ : (2*x*i-i^2)/25+3*(x-t)*k ≤ z)
    (he : exp z ≤ u) (hu : u*n ≤ P^2*a^3) :
    major t i v x ≤ P^2 * I (-t) i ^3 := by
  rw [major,hy]
  have hh : (2*x*i-i^2)/25+3*(x-t)*slope y i ≤ z := by
    rcases _root_.le_total 0 (3*(x-t)) with h'|h'
    · exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht.upper h')).trans h₂
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonpos_left ht.lower h')).trans h₁
  apply (mul_le_mul ((exp_le_exp.mpr hh).trans he) hx.mass.2
    (I_pos hx.len _).le ((exp_pos _).le.trans he)).trans
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ht.mass.1 3) (sq_nonneg _))

theorem joint_test (ht : Box (-t) i a b h k) (hj : Box t j m n p q)
    (ha : 0 < a) (hm : 0 < m) (hx : x ≤ t)
    (he : exp ((x-t)*h) ≤ r) (he' : exp ((t-x)*q) ≤ s)
    (hu : r/a + s/m ≤ Q) : joint t i j x ≤ Q := by
  apply le_trans _ hu
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.lower (sub_nonpos.mpr hx))
  have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj.upper (sub_nonneg.mpr hx))
  exact add_le_add (div_le_div₀ ((exp_pos _).le.trans he) (h₁.trans he) ha ht.mass.1)
    (div_le_div₀ ((exp_pos _).le.trans he') (h₂.trans he') hm hj.mass.1)

end AppendixE.Odds
