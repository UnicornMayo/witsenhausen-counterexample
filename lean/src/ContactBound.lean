import Barrier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Appendix D.1. Analytic consequences of the shifted Gaussian moments.
The density ratios and the coefficient lower bound are proved pointwise.
The remaining assumptions are the fixed-observation derivative identity
and the expectation of the majorant by Gaussian shifts. -/

open Real Set MeasureTheory
namespace Contact
noncomputable section

theorem exponential_test {f fp : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x, HasDerivAt f (fp x) x) (h0 : f 0 = 1)
    (hd : ∀ x ∈ Icc 0 u, f x ≤ fp x) : exp u ≤ f u := by
  let g := fun x => f x * exp (-x)
  have he (x : ℝ) : HasDerivAt g ((fp x-f x)*exp (-x)) x := by
    have hh := (h x).mul ((hasDerivAt_id' x).neg.exp)
    exact hh.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hg : MonotoneOn g (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (he x).continuousAt.continuousWithinAt
    · exact fun x _ => (he x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(he x).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hd x (interior_subset hx))) (exp_pos _).le
  have h1 := hg (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  unfold g at h1
  rw [h0,neg_zero,exp_zero,one_mul,exp_neg,←div_eq_mul_inv] at h1
  exact (one_le_div (exp_pos _)).mp h1

theorem taylor_upper {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 121/100) :
    exp u ≤ taylor u := by
  apply exponential_test hu (fp := fun x => 1+x+x^2/2+x^3/4) _ (by norm_num [taylor])
  · intro x hx
    unfold taylor
    linarith only [mul_le_mul_of_nonneg_right (hx.2.trans hl) (pow_nonneg hx.1 3),
      pow_nonneg hx.1 3]
  · intro x
    have h := hasDerivAt_id' x
    have d := ((((hasDerivAt_const x (1 : ℝ)).add h).add ((h.pow 2).div_const 2)).add
      ((h.pow 3).div_const 6)).add ((h.pow 4).div_const 16)
    exact d.congr_deriv (by norm_num; ring)

theorem half_upper {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 1) :
    exp u ≤ 1+u+u^2 := by
  apply exponential_test hu (f := fun x => 1+x+x^2) (fp := fun x => 1+2*x) _ (by norm_num)
  · intro x hx
    linarith [mul_le_mul_of_nonneg_right (hx.2.trans hl) hx.1]
  · intro x
    have h := hasDerivAt_id' x
    have d := ((hasDerivAt_const x (1 : ℝ)).add h).add (h.pow 2)
    exact d.congr_deriv (by norm_num)

theorem signed_exp (x : ℝ) : -(2/5) ≤ x*exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x-1)) (exp_pos x).le
  rw [← exp_add,show -x-1+x = -1 by ring,exp_neg,← one_div] at h
  have h' : 1/exp 1 ≤ 2/5 := (div_le_iff₀ (exp_pos _)).mpr (by linarith [exp_one_gt_d9])
  linarith

def ratio (t x : ℝ) := exp (-(t*x+t^2/2))
def coef (t x : ℝ) := x+(3*t-weight t*x)*ratio t x
def testH (t x : ℝ) := 1+t*x-weight t*ratio t x

theorem coefficient {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 11/10) (x : ℝ) :
    12/5*t*ratio t x ≤ coef t x := by
  have h2 : t^2 ≤ 121/100 := by nlinarith
  have a0 : 0 ≤ ratio t x := (exp_pos _).le
  have b0 : 0 ≤ weight t := sq_nonneg _
  unfold coef
  rcases le_total 0 x with h|h
  · have ha : ratio t x ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hb : weight t ≤ 1 := by
      unfold weight
      exact pow_le_one₀ (by linarith) (by nlinarith)
    have hh := mul_le_mul ha hb b0 zero_le_one
    linarith only [mul_le_mul_of_nonneg_left hh h,mul_nonneg ht a0]
  have hl : exp (t*x+t^2/2)-weight t ≤ exp (t*x)*(3/2*t^2) := by
    rw [exp_add]
    have he : exp (t^2/2) ≤ weight t + 3/2*t^2 := by
      unfold weight
      linarith only [half_upper (by positivity : 0 ≤ t^2/2) (by linarith)]
    have hx : exp (t*x) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht h)
    linarith only [mul_le_mul_of_nonneg_left he (exp_pos (t*x)).le,
      mul_le_mul_of_nonneg_right hx b0]
  have hb : x*(exp (t*x+t^2/2)-weight t) ≥ -3/5*t := by
    linarith only [mul_le_mul_of_nonpos_left hl h,
      mul_le_mul_of_nonneg_left (signed_exp (t*x)) ht]
  have inv : exp (t*x+t^2/2)*ratio t x = 1 := by
    unfold ratio
    rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [mul_le_mul_of_nonneg_right hb a0,congrArg (fun z => x*z) inv]
def probe (t x : ℝ) := 53*t/100+(54+14*t^2)*x/100 - x^3/12+x^5/200-x^7/10000

def work (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  t*(coef t x*(f x)^2-2*testH t x*f x)

def major (t x : ℝ) :=
  t*(2*probe t x*testH t x-coef t x*(probe t x)^2) +
    (testH t x-coef t x*probe t x)^2/(12/5*ratio t x)

/-- Completion of squares with an arbitrary pointwise test. -/
theorem majorant {C H A t : ℝ} (q y : ℝ) (ht : 0 ≤ t) (ha : 0 < A) (hc : t*A ≤ C) :
    -(t*(2*q*H-C*q^2)+(H-C*q)^2/A) ≤ t*(C*y^2-2*H*y) := by
  have h : -(H-C*q)^2/A ≤ t*(C*y^2-2*H*y)+t*(2*q*H-C*q^2) := by
    apply (div_le_iff₀ ha).mpr
    linarith only [sq_nonneg (H-C*q-A*t*(y-q)),
      mul_nonneg (mul_nonneg (mul_nonneg ht ha.le) (sub_nonneg.mpr hc)) (sq_nonneg (y-q))]
  rw [neg_div] at h
  linarith

variable {μ : Measure ℝ} {f : ℝ → ℝ} {t p z : ℝ}

/-- The assumptions depend on μ and f only through the two Gaussian
change-of-measure identities. Here f x is the report at t+x and z = E′(t). -/
structure Data (μ : Measure ℝ) (f : ℝ → ℝ) (t p z : ℝ) : Prop where
  cost : Integrable (work t f) μ
  test : Integrable (major t) μ
  stationary : t*z + (3+weight t)*t^2*p = 2*t^2 + ∫ x, work t f x ∂μ
  shift : (∫ x, major t x ∂μ) = J t+L t+exp (t^2)*R t


theorem square_nonneg (ht : 0 ≤ t) (hu : t ≤ 11/10) : 0 ≤ R t := by
  have h2 : t^2 ≤ 121/100 := by nlinarith
  rw [reduceR]
  linarith only [pow_le_pow_left₀ (sq_nonneg t) h2 2, pow_le_pow_left₀ (sq_nonneg t) h2 6,
    pow_nonneg (sq_nonneg t) 1,pow_nonneg (sq_nonneg t) 3,pow_nonneg (sq_nonneg t) 4,
    pow_nonneg (sq_nonneg t) 5,pow_nonneg (sq_nonneg t) 7,pow_nonneg (sq_nonneg t) 8]

theorem force (ht : 0 < t) (hu : t ≤ 11/10) (h : Data μ f t p z) :
    t*(P (t^2)+(3+weight t)*(17/100-p)) ≤ z := by
  have hj : -(∫ x, major t x ∂μ) ≤ ∫ x, work t f x ∂μ := by
    rw [← integral_neg]
    apply integral_mono h.test.neg h.cost
    intro x
    have he : t*(12/5*ratio t x) ≤ coef t x := by linarith only [coefficient ht.le hu x]
    exact majorant (probe t x) (f x) ht.le (mul_pos (by norm_num) (exp_pos _)) he
  apply le_of_mul_le_mul_left _ ht
  have hk := taylor_upper (sq_nonneg t) (by nlinarith)
  linarith only [h.stationary,h.shift,hj,identity t,mul_le_mul_of_nonneg_right hk (square_nonneg ht.le hu)]

theorem displacement_rate (ht : 0 < t) (hu : t ≤ 59/100) (hp : p ≤ 17/100)
    (h : Data μ f t p z) {x : ℝ} (hx : z = 2/25*(x-t)) :
    t ≤ 132/1000*x ∧ (p ≤ 11/100 → t ≤ 98/1000*x) := by
  have he : t*(5263/10000 + 365/100*(17/100-p)) ≤ z :=
    le_trans (mul_le_mul_of_nonneg_left (displacement ht.le hu hp).le ht.le)
      (force ht (by linarith) h)
  constructor
  · linarith only [he,hx,ht,mul_le_mul_of_nonneg_left hp ht.le]
  · intro hlow
    linarith only [he,hx,ht,mul_le_mul_of_nonneg_left hlow ht.le]

theorem force_base (ht : 0 < t) (hu : t ≤ 11/10) (hp : p ≤ 17/100)
    (h : Data μ f t p z) : t*P (t^2) ≤ z := by
  have he : 0 ≤ (3+weight t)*(17/100-p) :=
    mul_nonneg (add_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hp)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) ht.le).trans (force ht hu h)

theorem middle_excluded {v : ℝ} (hl : 59/100 ≤ t) (hu : t ≤ 11/10) (hp : p ≤ 17/100)
    (h : Data μ f t p z) (hc : Near t v z ∨
      (17/100 ≤ v ∧ ∃ d, d ≤ 403/50 ∧ Far t v z d)) : False := by
  have hh := (endpoints hl hu).trans_le (force_base (by linarith) hu hp h)
  rcases hc with he|⟨hv,d,hd,ht,_,hz⟩
  · linarith only [he.2,hl,hh]
  · linarith only [hh,hz,hd,hl,div_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ht.le)]

theorem upper_excluded {x : ℝ} {g gp gpp : ℝ → ℝ} (hl : 0 ≤ x) (hu : x ≤ 2/5)
    (hg : Curvature g gp gpp 2 (62/100) x) (hp : p ≤ 17/100)
    (h : Data μ f (11/10) p (gp 0))
    (hc : Near (11/10+x) (g x) (gp x) ∨
      (17/100 ≤ g x ∧ ∃ d, d ≤ 403/50 ∧ Far (11/10+x) (g x) (gp x) d)) : False := by
  exact long_excluded hl hu hg
    (final_endpoint.trans_le (force_base (by norm_num) le_rfl hp h)) hc

end
end Contact
