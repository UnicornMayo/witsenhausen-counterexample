import EOddsTerms

/-! Adverse extrema in the scaled polynomial terms. The quadratic
and cubic inequalities follow from a supporting line at 0.48 and
0.302 respectively. This improves 1.91 to 1.85 and 1.905. -/
noncomputable section
namespace AppendixE.Odds.Intv
set_option maxHeartbeats 2200000

variable {h a χ ω x y v q : ℝ}

private theorem scaled {n : ℕ} (hw : 0 ≤ ω) (hy : 0 < y)
    (hs : ω*y ≤ 10) (hx : 0 ≤ x) (hu : 10^n*x ≤ q*y^n) :
    ω^n*x ≤ q := by
  apply le_of_mul_le_mul_right _ (pow_pos hy n)
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hw hy.le) hs n) hx
  exact le_trans (le_of_eq (by rw [mul_pow];ring)) (hb.trans hu)

private theorem down {m : ℝ} (h : m ≤ 0) (hx : m ≤ x)
    (hw : 0 ≤ ω ∧ ω ≤ 1) (n : ℕ) : m ≤ ω^n*x := by
  rcases le_total 0 x with h₁|h₁
  · exact h.trans (mul_nonneg (pow_nonneg hw.1 _) h₁)
  exact hx.trans (by simpa using mul_le_mul_of_nonpos_right (pow_le_one₀ hw.1 hw.2 (n:=n)) h₁)

structure RawChi (a h χ ω : ℝ) : Prop where
  weight : 0 ≤ ω ∧ ω ≤ 1
  low : 0 ≤ h
  high : h ≤ 0.48
  relation : ω*(9*(1.04+h)) ≤ 10
  lower : -(h+0.012) ≤ χ
  upper : χ ≤ a

theorem RawChi.first (r : RawChi a h χ ω) :
    min 0 (1-5*a) ≤ ω^2*(1-5*χ) ∧ ω^2*(1-5*χ) ≤ 1.85 := by
  constructor
  · exact down (min_le_left _ _) ((min_le_right _ _).trans (by linarith only [r.upper])) r.weight 2
  · have hp : 0 ≤ 1+5*(h+0.012) := by linarith only [r.low]
    apply (mul_le_mul_of_nonneg_left (show 1-5*χ ≤ 1+5*(h+0.012) by linarith only [r.lower])
      (sq_nonneg ω)).trans
    exact scaled r.weight.1 (by linarith only [r.low]) r.relation hp
      (by nlinarith only [r.high,sq_nonneg (h-0.48)])

theorem RawChi.second (r : RawChi a h χ ω) :
    min 0 (1-7.5*a) ≤ ω^3*(1-7.5*χ) ∧ ω^3*(1-7.5*χ) ≤ 1.905 := by
  constructor
  · exact down (min_le_left _ _) ((min_le_right _ _).trans (by linarith only [r.upper])) r.weight 3
  · have hp : 0 ≤ 1+7.5*(h+0.012) := by linarith only [r.low]
    apply (mul_le_mul_of_nonneg_left (show 1-7.5*χ ≤ 1+7.5*(h+0.012) by linarith only [r.lower])
      (pow_nonneg r.weight.1 3)).trans
    exact scaled r.weight.1 (by linarith only [r.low]) r.relation hp
      (by nlinarith only [r.low,r.high,sq_nonneg (h-0.302),
        mul_nonneg r.low (sq_nonneg (h-0.302))])

theorem RawChi.third (r : RawChi a h χ ω) :
    min (-0.59) (a*(1-2.5*a)) ≤ ω^2*χ*(1-2.5*χ) ∧ ω^2*χ*(1-2.5*χ) ≤ 0.1 := by
  rw [mul_assoc]
  constructor
  · rcases le_total 0 χ with hx|hx
    · have hh : min (-0.59) (a*(1-2.5*a)) ≤ 0 := min_le_of_left_le (by norm_num)
      apply down hh _ r.weight
      by_cases hc : 0 ≤ 1-2.5*χ
      · exact hh.trans (mul_nonneg hx hc)
      have ht : 0 ≤ 2.5*(a+χ)-1 := by linarith only [r.upper,hx,hc]
      exact (min_le_right _ _).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr r.upper) ht])
    have hh : 0 ≤ (h+0.012)*(1+2.5*(h+0.012)) := by have := r.low;positivity
    have hs : ω^2*((h+0.012)*(1+2.5*(h+0.012))) ≤ 0.59 :=
      scaled r.weight.1 (by linarith only [r.low]) r.relation hh
        (by nlinarith only [r.high,mul_nonneg r.low (sub_nonneg.mpr r.high)])
    have hc := mul_le_mul (show -χ ≤ h+0.012 by linarith only [r.lower])
      (show 1-2.5*χ ≤ 1+2.5*(h+0.012) by linarith only [r.lower])
      (show 0 ≤ 1-2.5*χ by linarith only [hx]) (by linarith only [r.low])
    exact (min_le_left _ _).trans (by linarith only [hs,mul_le_mul_of_nonneg_left hc (sq_nonneg ω)])
  have hp : χ*(1-2.5*χ) ≤ 0.1 := by nlinarith only [sq_nonneg (χ-0.2)]
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg ω)).trans
    (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ r.weight.1 r.weight.2))

#print axioms RawChi.first
#print axioms RawChi.second
#print axioms RawChi.third
end AppendixE.Odds.Intv
