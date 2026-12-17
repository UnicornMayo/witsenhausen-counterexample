import FSpreadPosterior
import FCloud
import FRefit
/-! Bounded centered spreads of finite atomic action measures. The total
mass need not be one. The component laws are probability measures and
the support bounds are almost everywhere. -/

noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixE.Series
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000


theorem phi_translate (x w : ℝ) : phi (x-w) = phi x * exp (x*w-w^2/2) := by
  unfold phi
  rw [div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

theorem L2_shifted (a : ℝ) {W : Measure ℝ} [IsProbabilityMeasure W] {b : ℝ}
    (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) :
    Tendsto (fun n => ∫ y, phi (y-a) * (remain W n (y-a))^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ y, phi (y-a) * deriv (fun t => remain W n (t-a)) y ^ 2)
      atTop (𝓝 0) := by
  have d (n : ℕ) (y : ℝ) : deriv (fun t => remain W n (t-a)) y = deriv (remain W n) (y-a) :=
    (shift_diff (fun _ : Unit => a) (g:=fun _ => remain W n) () y
      (dremain hb n (y-a)).differentiableAt).deriv
  have v (n : ℕ) := integral_sub_right_eq_self (μ:=volume) (fun x => phi x * (remain W n x)^2) a
  have v' (n : ℕ) := integral_sub_right_eq_self (μ:=volume) (fun x => phi x * deriv (remain W n) x ^ 2) a
  simp_rw [d,v,v']
  exact L2_convergence hb hc

variable {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ) (hm : ∀ i, 0 < m i)
  {W : ι → Measure ℝ} (hw : ∀ i, IsProbabilityMeasure (W i)) {b v : ℝ}
include hm hw

theorem u_eq : Mix.u (atom m s) (cloud m s W) =
    Post.T m s (shifted s fun i => f (W i)) := by
  ext y
  have hp := (Post.pos m s hm y).ne'
  apply mul_left_cancel₀ hp
  rw [Post.T_mul m s hm,Mix.u,p_cloud s hm hw,p_atom s hm,mul_sub,
    mul_div_cancel₀ _ hp,mul_one,Post.p,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [phi_translate,integral_const_mul,shifted,f]
  ring

theorem u_lower (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0)
    (hv : ∀ i, moment (W i) 2 ≤ v) (y : ℝ) :
    exp (-v/2) ≤ 1 + Mix.u (atom m s) (cloud m s W) y := by
  rw [u_eq m s hm hw,Post.T_sum]
  have h : (∑ i, Post.πw m s i y * exp (-v/2)) ≤
      ∑ i, Post.πw m s i y * (1 + f (W i) (y-s i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hw i
    exact mul_le_mul_of_nonneg_left (jensen (hb i) (hc i) (hv i) _) (Post.pi_pos m s hm i y).le
  rw [← Finset.sum_mul] at h
  simpa only [shifted,mul_add,mul_one,Finset.sum_add_distrib,Post.pi_sum m s hm,one_mul] using h

theorem score_bound (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0) :
    let U := Mix.u (atom m s) (cloud m s W)
    Integrable (fun y => Mix.p (atom m s) y * deriv U y ^ 2) volume ∧
    (∫ y, Mix.p (atom m s) y * deriv U y ^ 2) ≤
      (∑ i, m i * moment (W i) 2 ^ 2) * tail b (Post.cD s) 0 := by
  simpa only [remain_zero,u_eq m s hm hw,p_atom s hm] using posterior_tail m s hm hw hb hc 0

/-- The same derivative tail bound in the original mixture coordinates.
The polynomial keeps orders 2 through n+1. -/
theorem score_tail (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0)
    (n : ℕ) :
    let R := Mix.u (atom m s) (cloud m s W) -
      Post.T m s (fun i y => (segment (W i) 0 n).eval (y - s i))
    Integrable (fun y => Mix.p (atom m s) y * deriv R y ^ 2) volume ∧
    (∫ y, Mix.p (atom m s) y * deriv R y ^ 2) ≤
      (∑ i, m i * moment (W i) 2 ^ 2) * tail b (Post.cD s) n := by
  have he : Mix.u (atom m s) (cloud m s W) -
      Post.T m s (fun i y => (segment (W i) 0 n).eval (y - s i)) =
      Post.T m s (shifted s fun i => remain (W i) n) := by
    ext y
    simp only [u_eq m s hm hw,Pi.sub_apply,Post.T_sum,shifted,remain,mul_sub,
      Finset.sum_sub_distrib]
  simpa only [he,p_atom s hm] using posterior_tail m s hm hw hb hc n

/-- L²(p) convergence of the posterior derivative series. -/
theorem posterior_L2 (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0) :
    let U := Mix.u (atom m s) (cloud m s W)
    let P := fun n => Post.T m s (fun i y => (segment (W i) 0 n).eval (y - s i))
    Tendsto (fun n => ∫ y, Mix.p (atom m s) y * (deriv U y - deriv (P n) y)^2)
      atTop (𝓝 0) := by
  intro U P
  have hU (y : ℝ) : DifferentiableAt ℝ U y := by
    unfold U
    rw [u_eq m s hm hw]
    refine (Post.dT m s hm _ y ?_).differentiableAt
    intro i
    have := hw i
    exact (shift_diff s (g:=fun j => f (W j)) i y (df (hb i) _).differentiableAt).differentiableAt
  have hP (n : ℕ) (y : ℝ) : DifferentiableAt ℝ (P n) y :=
    (Post.dT m s hm _ y (fun i => (Post.dpoly (segment (W i) 0 n) (s i) y).differentiableAt)).differentiableAt
  have ht : Tendsto (fun n => (∑ i, m i * moment (W i) 2 ^ 2) * tail b (Post.cD s) n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_zero b (Post.cD s)).const_mul (∑ i, m i * moment (W i) 2 ^ 2)
  apply squeeze_zero _ _ ht
  · intro n
    apply integral_nonneg
    intro y
    dsimp only [Pi.zero_apply]
    rw [p_atom s hm]
    exact mul_nonneg (Post.pos m s hm y).le (sq_nonneg _)
  · intro n
    have h : (∫ y, Mix.p (atom m s) y * deriv (U - P n) y ^ 2) ≤
        (∑ i, m i * moment (W i) 2 ^ 2) * tail b (Post.cD s) n :=
      (score_tail m s hm hw hb hc n).2
    simp_rw [deriv_sub (hU _) (hP n _)] at h
    exact h

/-- Appendix F.1, final displayed inequality. The j-th summand of
`tail b (Post.cD s) 0` corresponds to Hermite order j+2. -/
theorem refit_bound (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0)
    (hv : ∀ i, moment (W i) 2 ≤ v) :
    Mix.gain (atom m s) (cloud m s W) ≤
      exp (v/2) * (∑ i, m i * moment (W i) 2 ^ 2) * tail b (Post.cD s) 0 := by
  have := cloud_finite m s hw
  have hμ := atom_ne s hm
  have hν := cloud_ne s hm hw
  have h₂ := cloud_int s hm hw hb
  have h := score_bound m s hm hw hb hc
  rw [Mix.refit hμ hν h₂,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le)
  rw [← integral_const_mul]
  apply integral_mono (Mix.refit_int hμ hν h₂) (h.1.const_mul _)
  intro y
  let a := Mix.p (atom m s) y * deriv (Mix.u (atom m s) (cloud m s W)) y ^ 2
  have ha : 0 ≤ a := by
    unfold a
    rw [p_atom s hm]
    exact mul_nonneg (Post.pos m s hm y).le (sq_nonneg _)
  have hl := u_lower m s hm hw hb hc hv y
  refine (div_le_div_of_nonneg_left ha (exp_pos _) hl).trans_eq ?_
  rw [neg_div,Real.exp_neg,div_inv_eq_mul,mul_comm]

#print axioms L2_shifted
#print axioms u_eq
#print axioms u_lower
#print axioms posterior_L2
#print axioms score_tail
#print axioms score_bound
#print axioms refit_bound
end AppendixF.Spread
