import FSpread
import ESeriesHeatSec

/-! Appendix F in the manuscript at 33363ed. Keep the individual moments
in the posterior derivative estimate before using any support envelope.
In each component the offset n denotes the first Hermite order n + 2. -/
noncomputable section
namespace WitsExt.Hermite
open Real MeasureTheory AppendixA AppendixF AppendixF.Spread
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

/-- Contribution of Hermite order j to the derivative estimate. -/
def energy (W : Measure ℝ) (c : ℝ) (j : ℕ) :=
  ((j : ℝ) + c) * moment W j ^ 2 / j.factorial

variable {W : Measure ℝ} {b c : ℝ}

theorem energy_nonneg (W : Measure ℝ) (hc : 0 ≤ c) (j : ℕ) : 0 ≤ energy W c j := by
  unfold energy
  positivity

theorem energy_le [IsProbabilityMeasure W] (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : 0 ≤ c)
    (j : ℕ) : energy W c (j+2) ≤ moment W 2 ^ 2 * term b c j := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (moment_bound hb j) 2
  rw [sq_abs,mul_pow,←pow_mul,mul_comm j 2] at h
  unfold energy term
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (↑(j+2):ℝ)+c))
    (by positivity : 0 ≤ ((j+2).factorial : ℝ))) (le_of_eq (by ring))

theorem energy_series [IsProbabilityMeasure W] (hb : ∀ᵐ w ∂W, |w| ≤ b)
    (hc : 0 ≤ c) (n : ℕ) :
    Summable (fun j => energy W c (j+n+2)) ∧
    (∑' j, energy W c (j+n+2)) ≤ moment W 2 ^ 2 * tail b c n := by
  have hs := (summable_nat_add_iff n).mpr (summable_term b hc)
  have hu := hs.mul_left (moment W 2 ^ 2)
  have he : Summable (fun j => energy W c (j+n+2)) := Summable.of_nonneg_of_le
    (fun _ => energy_nonneg W hc _) (fun j => energy_le hb hc (j+n)) hu
  rw [tail, ← tsum_mul_left]
  exact ⟨he, he.tsum_le_tsum (fun j => energy_le hb hc (j+n)) hu⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ)
    (hm : ∀ i, 0 < m i) {Q : ι → Measure ℝ} (hw : ∀ i, IsProbabilityMeasure (Q i))
include hm hw

/-- The two inequalities in F.1, allowing each group to have its own
truncation order and bound on the magnitude of its displacement. -/
theorem posterior_tail_moments {B : ι → ℝ} (hb : ∀ i, ∀ᵐ w ∂Q i, |w| ≤ B i)
    (hc : ∀ i, (∫ w, w ∂Q i) = 0) (n : ι → ℕ) :
    let R := shifted s (fun i => remain (Q i) (n i))
    let c := Post.cD s
    let U := ∑ i, m i * ∑' j, energy (Q i) c (j+n i+2)
    Integrable (fun y => Post.p m s y * deriv (Post.T m s R) y ^ 2) volume ∧
    (∫ y, Post.p m s y * deriv (Post.T m s R) y ^ 2) ≤ U ∧
    U ≤ ∑ i, m i * (moment (Q i) 2 ^ 2 * tail (B i) c (n i)) := by
  intro R c U
  have h₀ : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  have bound : Integrable (fun y => Post.p m s y * deriv (Post.T m s R) y ^ 2) volume ∧
      (∫ y, Post.p m s y * deriv (Post.T m s R) y ^ 2) ≤ U := by
    apply polynomial_limit_bound m s hm (P:=fun k i => segment (Q i) (n i) k)
      (g:=fun i => remain (Q i) (n i))
    · intro i x
      have := hw i
      exact (dremain (hb i) (n i) x).differentiableAt
    · intro i x
      have := hw i
      exact segment_tendsto (hb i) (hc i) (n i) x
    · intro i x
      have := hw i
      exact dsegment_tendsto (hb i) (hc i) (n i) x
    intro k
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i).le
    have := hw i
    rw [segment_norm]
    exact (energy_series (hb i) h₀ (n i)).1.sum_le_tsum (Finset.range k)
      (fun _ _ => energy_nonneg _ h₀ _)
  refine ⟨bound.1,bound.2,Finset.sum_le_sum fun i _ => ?_⟩
  have := hw i
  exact mul_le_mul_of_nonneg_left (energy_series (hb i) h₀ (n i)).2 (hm i).le

#print axioms posterior_tail_moments
end WitsExt.Hermite

namespace WitsExt.Hermite
open Real MeasureTheory AppendixA AppendixF AppendixF.Spread
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ)
    (hm : ∀ i, 0 < m i) {Q : ι → Measure ℝ} (hw : ∀ i, IsProbabilityMeasure (Q i))
    {b : ℝ}
include hm hw

/-- F.1 at a common order r = n + 2, written in the original coordinates. -/
theorem score_tail_moments (hb : ∀ i, ∀ᵐ w ∂Q i, |w| ≤ b)
    (hc : ∀ i, (∫ w, w ∂Q i) = 0) (n : ℕ) :
    let R := Mix.u (atom m s) (cloud m s Q) -
      Post.T m s (fun i y => (segment (Q i) 0 n).eval (y - s i))
    let c := Post.cD s
    let U := ∑ i, m i * ∑' j, ((↑(j+n+2) + c) * moment (Q i) (j+n+2) ^ 2 /
                               (j+n+2).factorial)
    Integrable (fun y => Mix.p (atom m s) y * deriv R y ^ 2) volume ∧
    (∫ y, Mix.p (atom m s) y * deriv R y ^ 2) ≤ U ∧
    U ≤ (∑ i, m i * moment (Q i) 2 ^ 2) * tail b c n := by
  have he : Mix.u (atom m s) (cloud m s Q) -
      Post.T m s (fun i y => (segment (Q i) 0 n).eval (y - s i)) =
      Post.T m s (shifted s fun i => remain (Q i) n) := by
    ext y
    simp only [u_eq m s hm hw,Pi.sub_apply,Post.T_sum,shifted,remain,mul_sub,
      Finset.sum_sub_distrib]
  simpa only [he,p_atom s hm,Finset.sum_mul,mul_assoc,energy] using
    posterior_tail_moments m s hm hw (B:=fun _ => b) hb hc (fun _ => n)

/-- Keeping the moments through the last inequality can reduce the
refitting allowance without any change to the support assumptions. -/
theorem gain_moments (hb : ∀ i, ∀ᵐ w ∂Q i, |w| ≤ b)
    (hc : ∀ i, (∫ w, w ∂Q i) = 0) {v : ℝ} (hv : ∀ i, moment (Q i) 2 ≤ v) :
    let U := ∑ i, m i * ∑' j, energy (Q i) (Post.cD s) (j+2)
    Mix.gain (atom m s) (cloud m s Q) ≤ exp (v/2) * U ∧
    U ≤ (∑ i, m i * moment (Q i) 2 ^ 2) * tail b (Post.cD s) 0 := by
  intro U
  have := cloud_finite m s hw
  have hμ := atom_ne s hm
  have hν := cloud_ne s hm hw
  have h₂ := cloud_int s hm hw hb
  have h : Integrable (fun y => Mix.p (atom m s) y *
      deriv (Mix.u (atom m s) (cloud m s Q)) y ^ 2) volume ∧
      (∫ y, Mix.p (atom m s) y * deriv (Mix.u (atom m s) (cloud m s Q)) y ^ 2) ≤ U ∧
      U ≤ (∑ i, m i * moment (Q i) 2 ^ 2) * tail b (Post.cD s) 0 := by
    simpa only [remain_zero,u_eq m s hm hw,p_atom s hm,U,Finset.sum_mul,mul_assoc] using
      posterior_tail_moments m s hm hw (B:=fun _ => b) hb hc (fun _ => 0)
  refine ⟨?_,h.2.2⟩
  rw [Mix.refit hμ hν h₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.2.1 (exp_pos _).le)
  rw [← integral_const_mul]
  apply integral_mono (Mix.refit_int hμ hν h₂) (h.1.const_mul _)
  intro y
  let a := Mix.p (atom m s) y * deriv (Mix.u (atom m s) (cloud m s Q)) y ^ 2
  have ha : 0 ≤ a := by
    unfold a
    rw [p_atom s hm]
    exact mul_nonneg (Post.pos m s hm y).le (sq_nonneg _)
  have hl := u_lower m s hm hw hb hc hv y
  refine (div_le_div_of_nonneg_left ha (exp_pos _) hl).trans_eq ?_
  rw [neg_div,Real.exp_neg,div_inv_eq_mul,mul_comm]

#print axioms score_tail_moments
#print axioms gain_moments
end WitsExt.Hermite

namespace WitsExt.Overlap
open Real MeasureTheory AppendixE AppendixE.Series.Thermal

/-- F.2. Moments under the probability density K/π. -/
theorem normalized_moments :
    (∫ t : ℝ, t^2 * (Space.K t / π)) = π^2 ∧
    (∫ t : ℝ, t^4 * (Space.K t / π)) = 5*π^4 := by
  have hs : secCoeff 1 = π^3/2 := by
    rw [sec_step 1 (by decide)]
    norm_num [Finset.sum_range_succ,secTerm,sec_zero,Nat.factorial]
    ring
  have ht : secCoeff 2 = 5*π^5/24 := by
    rw [sec_step 2 (by decide)]
    norm_num [Finset.sum_range_succ,secTerm,sec_zero,Nat.factorial,hs]
    ring
  norm_num [secCoeff,M,integrand,Nat.factorial] at hs ht
  simp_rw [← mul_div_assoc,integral_div]
  constructor
  · rw [div_eq_iff pi_ne_zero]
    linarith only [hs]
  · rw [div_eq_iff pi_ne_zero]
    linarith only [ht]

#print axioms normalized_moments
end WitsExt.Overlap
