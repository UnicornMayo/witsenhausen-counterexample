import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two pointwise reductions used in D.3 and D.5. -/
open Real Set
namespace Branch
noncomputable section

def raw (k W X d : ℝ) := (k+d)*X-k^2+W^2/4+d^2
def loss (k W X d : ℝ) := max 0 (raw k W X d)

/-- Interchanging the adverse displacements increases the loss.
The inputs X ≤ Y are the two transformed observations. -/
theorem interchange {k W X Y a b : ℝ}
    (gap : 2*W < k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W) (xy : X ≤ Y) :
    loss k W X b + loss k W Y a ≤ loss k W X a + loss k W Y b := by
  have hb0 := ha.trans hab
  have hw := hb0.trans hb
  have hk : 0 ≤ k := by linarith
  have inc : raw k W X b ≤ raw k W Y b := by
    unfold raw
    linarith [mul_nonneg (add_nonneg hk hb0) (sub_nonneg.mpr xy)]
  unfold loss
  rcases le_total 0 (raw k W Y a) with h|h
  · have hy : 0 ≤ Y := by
      by_contra! bad
      unfold raw at h
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hk ha) bad.le
      have h₃ := pow_le_pow_left₀ ha (hab.trans hb) 2
      have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ 2*W) gap.le 2
      nlinarith [sq_pos_of_pos (show 0 < k by linarith)]
    have inc' : raw k W Y a ≤ raw k W Y b := by
      unfold raw
      linarith [mul_nonneg (sub_nonneg.mpr hab) hy, pow_le_pow_left₀ ha hab 2]
    rw [max_eq_right h, max_eq_right (h.trans inc')]
    rcases le_total (raw k W X b) 0 with e|e
    · rw [max_eq_left e]
      exact add_le_add (le_max_left _ _) inc'
    rw [max_eq_right e]
    apply le_trans _ (add_le_add (le_max_right 0 (raw k W X a)) (le_refl (raw k W Y b)))
    unfold raw
    linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr xy)]
  · rw [max_eq_left h, add_zero]
    exact (max_le_max le_rfl inc).trans (le_add_of_nonneg_left (le_max_left _ _))

def test (u m A C b : ℝ) :=
  exp (A+(u-m)*b) + exp (C+b^2/2-m*b)

theorem convex (u m A C : ℝ) : ConvexOn ℝ univ (test u m A C) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have t := convexOn_exp.2 (mem_univ (A+(u-m)*x)) (mem_univ (A+(u-m)*y)) ha hb hab
  have s := convexOn_exp.2 (mem_univ (C+x^2/2-m*x)) (mem_univ (C+y^2/2-m*y)) ha hb hab
  simp only [smul_eq_mul] at t s ⊢
  have e : A+(u-m)*(a*x+b*y) = a*(A+(u-m)*x)+b*(A+(u-m)*y) := by
    rw [show b = 1-a by linarith]; ring
  have q : C+(a*x+b*y)^2/2-m*(a*x+b*y) ≤ a*(C+x^2/2-m*x)+b*(C+y^2/2-m*y) := by
    have pos := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
    rw [show b = 1-a by linarith] at pos ⊢
    linarith
  unfold test
  rw [e]
  linarith [(exp_le_exp.mpr q).trans s]

/-- The loss of weight decreases linearly with the distance h on
the incoming branch. Test the sloping boundary by convexity. -/
theorem sloping (u m A C d L r : ℝ) :
    ConvexOn ℝ univ (fun h => test u m A (C-r*h) (d+L*h)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have t := convexOn_exp.2 (mem_univ (A+(u-m)*(d+L*x)))
    (mem_univ (A+(u-m)*(d+L*y))) ha hb hab
  have s := convexOn_exp.2 (mem_univ (C-r*x+(d+L*x)^2/2-m*(d+L*x)))
    (mem_univ (C-r*y+(d+L*y)^2/2-m*(d+L*y))) ha hb hab
  simp only [smul_eq_mul] at t s ⊢
  have e : A+(u-m)*(d+L*(a*x+b*y)) =
      a*(A+(u-m)*(d+L*x))+b*(A+(u-m)*(d+L*y)) := by
    rw [show b = 1-a by linarith]; ring
  have q : C-r*(a*x+b*y)+(d+L*(a*x+b*y))^2/2-m*(d+L*(a*x+b*y)) ≤
      a*(C-r*x+(d+L*x)^2/2-m*(d+L*x))+b*(C-r*y+(d+L*y)^2/2-m*(d+L*y)) := by
    have pos := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L*(x-y)))
    rw [show b = 1-a by linarith] at pos ⊢
    linarith
  unfold test
  rw [e]
  linarith [(exp_le_exp.mpr q).trans s]

/-- The same three vertices work for any nonnegative discount rate. -/
theorem vertices {u m A C d L r l c h b : ℝ} (hr : 0 ≤ r)
    (hh : h ∈ Icc 0 c) (hb : b ∈ Icc l (d+L*h))
    (lo : test u m A C l ≤ 1) (mid : test u m A C d ≤ 1)
    (hi : test u m A (C-r*c) (d+L*c) ≤ 1) :
    test u m A (C-r*h) b ≤ 1 := by
  have low : test u m A (C-r*h) l ≤ 1 := by
    refine le_trans ?_ lo
    unfold test
    exact add_le_add le_rfl (exp_le_exp.mpr (by linarith [mul_nonneg hr hh.1]))
  have high : test u m A (C-r*h) (d+L*h) ≤ 1 := by
    refine le_trans ((sloping u m A C d L r).le_max_of_mem_Icc
      (mem_univ 0) (mem_univ c) hh) ?_
    exact max_le (by simpa using mid) hi
  exact le_trans ((convex u m A (C-r*h)).le_max_of_mem_Icc
    (mem_univ l) (mem_univ (d+L*h)) hb) (max_le low high)

/-- Pointwise price of an earlier action under a posterior comparison. -/
theorem earlier {u m b T A w : ℝ} (h : T ≤ A)
    (hw : exp (A+(u-m)*b)+w*exp (b^2/2-m*b) ≤ 1) :
    w ≤ exp (m*b-b^2/2)-exp T*exp (u*b-b^2/2) := by
  apply le_of_mul_le_mul_right _ (exp_pos (b^2/2-m*b))
  rw [sub_mul, mul_assoc, ← exp_add, ← exp_add, ← exp_add,
      show m*b-b^2/2+(b^2/2-m*b)=0 by ring, exp_zero,
      show T+(u*b-b^2/2+(b^2/2-m*b))=T+(u-m)*b by ring]
  linarith [exp_le_exp.mpr (add_le_add_left h ((u-m)*b))]

/-- The omitted population has nonpositive offset. -/
theorem later {u m T b : ℝ} (hu : 0 ≤ u) (hb : b ≤ 0) :
    -exp T ≤ exp (m*b-b^2/2)-exp T*exp (u*b-b^2/2) := by
  have h : exp (u*b-b^2/2) ≤ 1 := exp_le_one_iff.mpr
    (by linarith [mul_nonpos_of_nonneg_of_nonpos hu hb, sq_nonneg b])
  linarith [exp_pos (m*b-b^2/2),mul_le_mul_of_nonneg_left h (exp_pos T).le]


end
end Branch

open MeasureTheory
namespace Branch

/-- Averaging the two-draw comparison. This holds under an arbitrary
    probability measure, including the tilted observation law in D.3. -/
theorem decouple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {f : Ω × Ω → ℝ}
    (hg : Integrable g μ) (hf : Integrable f (μ.prod μ))
    (hs : ∀ x y, g x + g y ≤ f (x,y) + f (y,x)) :
    ∫ x, g x ∂μ ≤ ∫ z, f z ∂μ.prod μ := by
  have bound : (∫ z, g z.1 + g z.2 ∂μ.prod μ) ≤
      ∫ z, f z + f z.swap ∂μ.prod μ := by
    exact integral_mono ((hg.comp_fst μ).add (hg.comp_snd μ)) (hf.add hf.swap)
      (fun z => hs z.1 z.2)
  rw [integral_add (hg.comp_fst μ) (hg.comp_snd μ),
      integral_add hf (show Integrable (fun z => f z.swap) (μ.prod μ) from hf.swap),
      integral_prod_swap, integral_fun_fst, integral_fun_snd] at bound
  simp only [probReal_univ, one_smul] at bound
  linarith

/-- The actual ordering used for the posterior loss. -/
theorem independent_loss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {W k : ℝ} {D d : ℝ → ℝ} (gap : 2*W < k)
    (hd : ∀ t, d t ∈ Icc 0 W) (hx : Monotone D) (hy : Antitone d)
    (h₁ : Integrable (fun t => loss k W (D t) (d t)) μ)
    (h₂ : Integrable (fun z => loss k W (D z.1) (d z.2)) (μ.prod μ)) :
    (∫ t, loss k W (D t) (d t) ∂μ) ≤ ∫ z, loss k W (D z.1) (d z.2) ∂μ.prod μ := by
  apply decouple h₁ h₂
  intro x y
  rcases le_total x y with e|e
  · exact interchange gap (hd y).1 (hy e) (hd x).2 (hx e)
  · simpa only [add_comm] using interchange gap (hd x).1 (hy e) (hd y).2 (hx e)

/-- A posterior obstacle for any two populations with an ordered cut.
The last hypothesis is the score bound after exponentiation.
The cost e(s) enters through T, the norm of the score test times √e(s). -/
theorem posterior {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure ν]
    {w b : Ω → ℝ} {u m T A : ℝ} (hu : 0 ≤ u) (ht : T ≤ A)
    (left : ∀ᵐ i ∂μ, exp (A+(u-m)*b i) + w i*exp ((b i)^2/2-m*b i) ≤ 1)
    (right : ∀ᵐ i ∂ν, b i ≤ 0)
    (hw : Integrable w μ)
    {f : Ω → ℝ} (hf : ∀ i, f i =
      exp (m*b i-(b i)^2/2)-exp T*exp (u*b i-(b i)^2/2))
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (score : (∫ i, f i ∂μ) + (∫ i, f i ∂ν) ≤ 0) :
    (∫ i, w i ∂μ) ≤ ν.real univ * exp T := by
  have h1 : (∫ i, w i ∂μ) ≤ ∫ i, f i ∂μ := by
    apply integral_mono_ae hw hμ
    filter_upwards [left] with i hi
    rw [hf i]
    exact earlier ht hi
  have h2 : (∫ _i, -exp T ∂ν) ≤ ∫ i, f i ∂ν := by
    apply integral_mono_ae (integrable_const _) hν
    filter_upwards [right] with i hi
    rw [hf i]
    exact later hu hi
  rw [integral_const, smul_eq_mul] at h2
  linarith only [h1,h2,score]

/-- The two risk levels in the second switch test are incompatible
with the derivative cap. The energy inequality is an analytic input. -/
theorem energy {p q v : ℝ} (hp : p ≤ 17/100) (hq : 212/1000 ≤ q)
    (hQ : q ≤ 31/100) (hv : 0 ≤ v)
    (he : (q-p)*(2062/1000-3*(q+p)) ≤ v^2) : 196/1000 < v := by
  have mono1 : 0 ≤ (17/100-p)*(2062/1000-3*(17/100+p)) :=
    mul_nonneg (by linarith) (by linarith)
  have mono2 : 0 ≤ (q-212/1000)*(2062/1000-3*(q+212/1000)) :=
    mul_nonneg (by linarith) (by linarith)
  by_contra! h
  linarith only [he,mono1,mono2,pow_le_pow_left₀ hv h 2]
end Branch
