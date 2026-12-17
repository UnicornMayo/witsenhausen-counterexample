import FSpread

/-! The full derivative identity holds for the limiting Hermite functions,
including both variance terms. Bounded displacement permits exponential
growth in the component and its first derivative. -/
noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixF.Post
set_option maxHeartbeats 2400000

variable {W : Measure ℝ} [IsProbabilityMeasure W] {b : ℝ}

theorem envelope (n : ℕ) {x w r : ℝ} (hx : |x| ≤ r) (hw : |w| ≤ b) :
    ‖w^n * exp (x*w-w^2/2)‖ ≤ b^n * exp (r*b) := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw _) (exp_le hx hw)
    (exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hw) _)

theorem moment_good (hb : ∀ᵐ w ∂W, |w| ≤ b) (s : ℝ) (n : ℕ) :
    Good (fun y => ∫ w, w^n * exp ((y-s)*w-w^2/2) ∂W) := by
  have hb' : 0 ≤ b := by
    obtain ⟨w,hw⟩ := hb.exists
    exact (abs_nonneg _).trans hw
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro y
    refine continuousAt_of_dominated
      (F:=fun t w : ℝ => w^n * exp ((t-s)*w-w^2/2)) (μ:=W)
      (Eventually.of_forall (by intro; fun_prop)) ?_
      (integrable_const (b^n * exp ((|y-s|+1)*b))) (Eventually.of_forall (by intro; fun_prop))
    filter_upwards [Metric.ball_mem_nhds y one_pos] with t ht
    filter_upwards [hb] with w hw
    refine envelope n ?_ hw
    rw [Metric.mem_ball,Real.dist_eq] at ht
    linarith only [ht,abs_add_le (t-y) (y-s),show |t-y+(y-s)| = |t-s| by ring_nf]
  have htilt (a : ℝ) : Multiplier (fun y => exp ((y-s)*a)) := by
    simp_rw [sub_mul,sub_eq_add_neg,exp_add]
    exact (Multiplier.tilt a).mul (Multiplier.of_mod (AppendixE.Fit.Mod.const _))
  refine ((Good.const (b^n)).growth.mul ((htilt b).add (htilt (-b)))).dominate ?_
  intro y
  have he : |∫ w, w^n * exp ((y-s)*w-w^2/2) ∂W| ≤ b^n * exp (|y-s| * b) := by
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ:=W) (f:=fun w => w^n * exp ((y-s)*w-w^2/2))
      (hb.mono (fun w hw => envelope n le_rfl hw))
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb' n))
  rcases le_total 0 (y-s) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,neg_mul,← mul_neg]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem nice_component (hb : ∀ᵐ w ∂W, |w| ≤ b) (s : ℝ) :
    Nice (fun y => f W (y-s)) := by
  have hg : Good (fun y => f W (y-s)) := by
    simpa only [f,pow_zero,one_mul] using (moment_good hb s 0).sub (Good.const 1)
  have hd (y : ℝ) : HasDerivAt (fun t => f W (t-s))
      (∫ w, w*exp ((y-s)*w-w^2/2) ∂W) y :=
    by
      have he := shift_diff (fun _ : Unit => s) (g:=fun _ => f W) () y (df hb (y-s)).differentiableAt
      rw [(df hb (y-s)).deriv] at he
      exact he
  refine ⟨hg,fun y => (hd y).differentiableAt,?_⟩
  rw [funext fun y => (hd y).deriv]
  simpa only [pow_one] using moment_good hb s 1

theorem limiting_identity {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ)
    (hm : ∀ i, 0 < m i) {Q : ι → Measure ℝ} (hw : ∀ i, IsProbabilityMeasure (Q i))
    (hb : ∀ i, ∀ᵐ w ∂Q i, |w| ≤ b) :
    let F := shifted s fun i => f (Q i)
    let u := Mix.u (atom m s) (cloud m s Q)
    (∫ y, p m s y * deriv u y ^ 2) =
      (∑ i, m i * ∫ y, phi (y-s i) * deriv (F i) y ^ 2) +
      ∫ y, p m s y * (deriv (g m s) y * u y ^ 2 +
        Var m s F y - Var m s (C s F) y) := by
  dsimp only
  rw [u_eq m s hm hw]
  exact Post.identity m s hm (fun i => nice_component (hb i) (s i))

#print axioms limiting_identity
end AppendixF.Spread
