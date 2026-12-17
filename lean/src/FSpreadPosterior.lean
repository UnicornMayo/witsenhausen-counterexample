import FSpreadLimit
import FPostPoly
/-! Transfer a uniform polynomial energy bound to a pointwise limit with
pointwise derivative convergence. Apply it at each Hermite tail order. -/

noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixE.Series
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000


variable {ι : Type*}
def shifted (s : ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (y : ℝ) := g i (y - s i)

theorem shift_diff (s : ι → ℝ) {g : ι → ℝ → ℝ} (i : ι) (y : ℝ)
    (h : DifferentiableAt ℝ (g i) (y-s i)) :
    HasDerivAt (shifted s g i) (deriv (g i) (y-s i)) y :=
  (h.hasDerivAt.comp y ((hasDerivAt_id' y).sub_const (s i))).congr_deriv (mul_one _)

variable [Fintype ι] (m s : ι → ℝ)
theorem T_tendsto {G : ℕ → ι → ℝ → ℝ} {g : ι → ℝ → ℝ} (y : ℝ)
    (ht : ∀ i, Tendsto (fun k => G k i y) atTop (𝓝 (g i y))) :
    Tendsto (fun k => Post.T m s (G k) y) atTop (𝓝 (Post.T m s g y)) := by
  simp_rw [Post.T_sum]
  exact tendsto_finsetSum _ fun i _ => (ht i).const_mul _

variable [Nonempty ι] (hm : ∀ i, 0 < m i)
include hm

theorem derivT_tendsto {G : ℕ → ι → ℝ → ℝ} {g : ι → ℝ → ℝ}
    (hG : ∀ k i, Differentiable ℝ (G k i)) (hg : ∀ i, Differentiable ℝ (g i))
    (ht : ∀ i x, Tendsto (fun k => G k i x) atTop (𝓝 (g i x)))
    (hd : ∀ i x, Tendsto (fun k => deriv (G k i) x) atTop (𝓝 (deriv (g i) x))) (y : ℝ) :
    Tendsto (fun k => deriv (Post.T m s (shifted s (G k))) y)
      atTop (𝓝 (deriv (Post.T m s (shifted s g)) y)) := by
  have hG' (k i) := shift_diff s (g:=G k) i y (hG k i _)
  have hg' (i) := shift_diff s (g:=g) i y (hg i _)
  simp_rw [(Post.dT m s hm (shifted s (G _)) y (fun i => (hG' _ i).differentiableAt)).deriv,
    (Post.dT m s hm (shifted s g) y (fun i => (hg' i).differentiableAt)).deriv]
  refine Tendsto.sub (Tendsto.const_mul _ (T_tendsto m s y (fun i => ht i _)))
    (T_tendsto m s y ?_)
  intro i
  simp_rw [Post.C, (hG' _ i).deriv, (hg' i).deriv]
  exact ((ht i _).const_mul _).sub (hd i _)

theorem polynomial_limit_bound {P : ℕ → ι → Polynomial ℝ} {g : ι → ℝ → ℝ} {B : ℝ}
    (hg : ∀ i, Differentiable ℝ (g i))
    (ht : ∀ i x, Tendsto (fun k => (P k i).eval x) atTop (𝓝 (g i x)))
    (hd : ∀ i x, Tendsto (fun k => deriv (fun t => (P k i).eval t) x)
      atTop (𝓝 (deriv (g i) x)))
    (hB : ∀ k, (∑ i, m i * ((∫ y, phi y * deriv (fun x => (P k i).eval x) y ^ 2) +
        Post.cD s * ∫ y, phi y * ((P k i).eval y)^2)) ≤ B) :
    Integrable (fun y => Post.p m s y * deriv (Post.T m s (shifted s g)) y ^ 2) volume ∧
    (∫ y, Post.p m s y * deriv (Post.T m s (shifted s g)) y ^ 2) ≤ B := by
  let G := fun k i x => (P k i).eval x
  have hG (k i) : Differentiable ℝ (G k i) := fun x => ((P k i).hasDerivAt x).differentiableAt
  apply fatou (F:=fun k y => Post.p m s y * deriv (Post.T m s (shifted s (G k))) y ^ 2)
  · intro k
    have h := Post.polynomial_bound m s hm (P k)
    exact ⟨h.1,h.2.trans (hB k)⟩
  · exact fun _ => (Post.p_cont m s).measurable.mul ((measurable_deriv _).pow_const _)
  · exact fun _ y => mul_nonneg (Post.pos m s hm y).le (sq_nonneg _)
  · exact fun y => ((derivT_tendsto m s hm hG hg ht hd y).pow 2).const_mul _

variable {W : ι → Measure ℝ} {b : ℝ}

/-- Squared derivative norm of the posterior Hermite tail from order n+2. -/
theorem posterior_tail (hw : ∀ i, IsProbabilityMeasure (W i))
    (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0) (n : ℕ) :
    let r := shifted s (fun i => remain (W i) n)
    Integrable (fun y => Post.p m s y * deriv (Post.T m s r) y ^ 2) volume ∧
    (∫ y, Post.p m s y * deriv (Post.T m s r) y ^ 2) ≤
      (∑ i, m i * moment (W i) 2 ^ 2) * tail b (Post.cD s) n := by
  apply polynomial_limit_bound m s hm (P:=fun k i => segment (W i) n k)
    (g:=fun i => remain (W i) n)
  · intro i x
    have := hw i
    exact (dremain (hb i) n x).differentiableAt
  · intro i x
    have := hw i
    exact segment_tendsto (hb i) (hc i) n x
  · intro i x
    have := hw i
    exact dsegment_tendsto (hb i) (hc i) n x
  intro k
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have := hw i
  rw [mul_assoc]
  have hp : 0 ≤ Post.cD s := zero_le_one.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (segment_bound (hb i) hp n k) (hm i).le

#print axioms polynomial_limit_bound
#print axioms posterior_tail
end AppendixF.Spread
