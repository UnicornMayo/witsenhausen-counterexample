import EOddsEnvelope

/-! Uniform exponential supports with range reduction. -/
noncomputable section
namespace AppendixE.Odds.Arc.Scalar
open Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

def p1 (x : ℝ) := x+1
theorem dp1 (x : ℝ) : HasDerivAt p1 1 x := (hasDerivAt_id' x).add_const 1
theorem s1 (x : ℝ) : p1 x ≤ exp x := add_one_le_exp _

def p2 (x : ℝ) := p1 x + x^2/2
theorem dp2 (x : ℝ) : HasDerivAt p2 (p1 x) x :=
  ((dp1 x).add (((hasDerivAt_id' x).pow 2).div_const 2)).congr_deriv
    (by unfold p1; norm_num; ring)

def p3 (x : ℝ) := p2 x + x^3/6
theorem dp3 (x : ℝ) : HasDerivAt p3 (p2 x) x :=
  ((dp2 x).add (((hasDerivAt_id' x).pow 3).div_const 6)).congr_deriv
    (by unfold p2; norm_num; ring)
theorem s3 (x : ℝ) : p3 x ≤ exp x := by
  apply sub_nonneg.mp
  exact Exponential.second (f:=fun z => exp z-p3 z) (g:=fun z => exp z-p2 z)
    (j:=fun z => exp z-p1 z) (fun z => (hasDerivAt_exp z).sub (dp3 z))
    (fun z => (hasDerivAt_exp z).sub (dp2 z))
    (by norm_num [p3,p2,p1])
    (by norm_num [p2,p1])
    (fun z => sub_nonneg.mpr (s1 z)) x

def p4 (x : ℝ) := p3 x + x^4/24
theorem dp4 (x : ℝ) : HasDerivAt p4 (p3 x) x :=
  ((dp3 x).add (((hasDerivAt_id' x).pow 4).div_const 24)).congr_deriv
    (by unfold p3; norm_num; ring)

def p5 (x : ℝ) := p4 x + x^5/120
theorem dp5 (x : ℝ) : HasDerivAt p5 (p4 x) x :=
  ((dp4 x).add (((hasDerivAt_id' x).pow 5).div_const 120)).congr_deriv
    (by unfold p4; norm_num; ring)
theorem s5 (x : ℝ) : p5 x ≤ exp x := by
  apply sub_nonneg.mp
  exact Exponential.second (f:=fun z => exp z-p5 z) (g:=fun z => exp z-p4 z)
    (j:=fun z => exp z-p3 z) (fun z => (hasDerivAt_exp z).sub (dp5 z))
    (fun z => (hasDerivAt_exp z).sub (dp4 z))
    (by norm_num [p5,p4,p3,p2,p1])
    (by norm_num [p4,p3,p2,p1])
    (fun z => sub_nonneg.mpr (s3 z)) x

def p6 (x : ℝ) := p5 x + x^6/720
theorem dp6 (x : ℝ) : HasDerivAt p6 (p5 x) x :=
  ((dp5 x).add (((hasDerivAt_id' x).pow 6).div_const 720)).congr_deriv
    (by unfold p5; norm_num; ring)

def p7 (x : ℝ) := p6 x + x^7/5040
theorem dp7 (x : ℝ) : HasDerivAt p7 (p6 x) x :=
  ((dp6 x).add (((hasDerivAt_id' x).pow 7).div_const 5040)).congr_deriv
    (by unfold p6; norm_num; ring)
theorem s7 (x : ℝ) : p7 x ≤ exp x := by
  apply sub_nonneg.mp
  exact Exponential.second (f:=fun z => exp z-p7 z) (g:=fun z => exp z-p6 z)
    (j:=fun z => exp z-p5 z) (fun z => (hasDerivAt_exp z).sub (dp7 z))
    (fun z => (hasDerivAt_exp z).sub (dp6 z))
    (by norm_num [p7,p6,p5,p4,p3,p2,p1])
    (by norm_num [p6,p5,p4,p3,p2,p1])
    (fun z => sub_nonneg.mpr (s5 z)) x

def p8 (x : ℝ) := p7 x + x^8/40320
theorem dp8 (x : ℝ) : HasDerivAt p8 (p7 x) x :=
  ((dp7 x).add (((hasDerivAt_id' x).pow 8).div_const 40320)).congr_deriv
    (by unfold p7; norm_num; ring)

def p9 (x : ℝ) := p8 x + x^9/362880
theorem dp9 (x : ℝ) : HasDerivAt p9 (p8 x) x :=
  ((dp8 x).add (((hasDerivAt_id' x).pow 9).div_const 362880)).congr_deriv
    (by unfold p8; norm_num; ring)
theorem s9 (x : ℝ) : p9 x ≤ exp x := by
  apply sub_nonneg.mp
  exact Exponential.second (f:=fun z => exp z-p9 z) (g:=fun z => exp z-p8 z)
    (j:=fun z => exp z-p7 z) (fun z => (hasDerivAt_exp z).sub (dp9 z))
    (fun z => (hasDerivAt_exp z).sub (dp8 z))
    (by norm_num [p9,p8,p7,p6,p5,p4,p3,p2,p1])
    (by norm_num [p8,p7,p6,p5,p4,p3,p2,p1])
    (fun z => sub_nonneg.mpr (s7 z)) x

def p10 (x : ℝ) := p9 x + x^10/3628800
theorem dp10 (x : ℝ) : HasDerivAt p10 (p9 x) x :=
  ((dp9 x).add (((hasDerivAt_id' x).pow 10).div_const 3628800)).congr_deriv
    (by unfold p9; norm_num; ring)

def p11 (x : ℝ) := p10 x + x^11/39916800
theorem dp11 (x : ℝ) : HasDerivAt p11 (p10 x) x :=
  ((dp10 x).add (((hasDerivAt_id' x).pow 11).div_const 39916800)).congr_deriv
    (by unfold p10; norm_num; ring)
theorem s11 (x : ℝ) : p11 x ≤ exp x := by
  apply sub_nonneg.mp
  exact Exponential.second (f:=fun z => exp z-p11 z) (g:=fun z => exp z-p10 z)
    (j:=fun z => exp z-p9 z) (fun z => (hasDerivAt_exp z).sub (dp11 z))
    (fun z => (hasDerivAt_exp z).sub (dp10 z))
    (by norm_num [p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1])
    (by norm_num [p10,p9,p8,p7,p6,p5,p4,p3,p2,p1])
    (fun z => sub_nonneg.mpr (s9 z)) x

def p12 (x : ℝ) := p11 x + x^12/479001600
theorem dp12 (x : ℝ) : HasDerivAt p12 (p11 x) x :=
  ((dp11 x).add (((hasDerivAt_id' x).pow 12).div_const 479001600)).congr_deriv
    (by unfold p11; norm_num; ring)

def p13 (x : ℝ) := p12 x + x^13/6227020800
theorem dp13 (x : ℝ) : HasDerivAt p13 (p12 x) x :=
  ((dp12 x).add (((hasDerivAt_id' x).pow 13).div_const 6227020800)).congr_deriv
    (by unfold p12; norm_num; ring)
theorem s13 (x : ℝ) : p13 x ≤ exp x := by
  apply sub_nonneg.mp
  exact Exponential.second (f:=fun z => exp z-p13 z) (g:=fun z => exp z-p12 z)
    (j:=fun z => exp z-p11 z) (fun z => (hasDerivAt_exp z).sub (dp13 z))
    (fun z => (hasDerivAt_exp z).sub (dp12 z))
    (by norm_num [p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1])
    (by norm_num [p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1])
    (fun z => sub_nonneg.mpr (s11 z)) x

def T (x : ℝ) := p13 (x/32)

theorem low {x r : ℝ} (hy : 0 ≤ T x) (hs : r ≤ (T x)^32) : r ≤ exp x := by
  have hv := pow_le_pow_left₀ hy (s13 _) 32
  rw [←exp_nat_mul,show (↑(32:ℕ):ℝ)*(x/32) = x by norm_num;ring] at hv
  exact hs.trans hv

theorem high {x r : ℝ} (hr : 0 < r) (hy : 0 ≤ T (-x))
    (hs : 1 ≤ r*(T (-x))^32) : exp x ≤ r := by
  have he := low (x:=-x) (r:=1/r) hy (by rw [div_le_iff₀ hr,mul_comm];exact hs)
  rw [exp_neg,←one_div,one_div_le_one_div hr (exp_pos _)] at he
  exact he

#print axioms low
#print axioms high
end AppendixE.Odds.Arc.Scalar
