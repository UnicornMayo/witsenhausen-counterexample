import FSpreadPartial
/-! Convergent Hermite expansion of a shifted Gaussian density ratio under
an arbitrary bounded centered law, including its derivative. -/

noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixE.Series
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000


def f (W : Measure ℝ) (x : ℝ) := (∫ w, exp (x*w-w^2/2) ∂W) - 1

def remain (W : Measure ℝ) (n : ℕ) (x : ℝ) :=
  f W x - (segment W 0 n).eval x

theorem remain_zero (W : Measure ℝ) : remain W 0 = f W := by
  ext x; simp [remain,segment_eval]

variable {W : Measure ℝ} [IsProbabilityMeasure W] {b v : ℝ}

theorem averaged_generating (hb : ∀ᵐ w ∂W, |w| ≤ b) (a : ℕ) (x : ℝ) :
    HasSum (fun j => moment W (j+a) / j.factorial * H j x)
      (∫ w, w^a * exp (x*w-w^2/2) ∂W) := by
  let F := fun j (w : ℝ) => H j x / j.factorial * w^(j+a)
  let B := fun j => |H j x / j.factorial * b^j| * b^a
  have hB : Summable B := (generating x b).summable.abs.mul_right _
  have hF : ∀ j, AEStronglyMeasurable (F j) W := by intro; unfold F; fun_prop
  have hm (j : ℕ) : ∀ᵐ w ∂W, ‖F j w‖ ≤ B j := by
    filter_upwards [hb] with w hw
    have hb' : 0 ≤ b := (abs_nonneg _).trans hw
    unfold F B
    rw [norm_eq_abs,abs_mul,abs_pow,abs_mul,abs_pow,abs_of_nonneg hb',
      mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw _) (abs_nonneg _)
  have hs : ∀ᵐ w ∂W, HasSum (fun j => F j w) (w^a * exp (x*w-w^2/2)) := by
    filter_upwards with w
    apply ((generating x w).mul_left (w^a)).congr_fun
    intro j
    unfold F
    rw [pow_add]
    ring
  refine (hasSum_integral_of_dominated_convergence (fun j _ => B j) hF hm
    (ae_of_all _ fun _ => hB) (integrable_const _) hs).congr_fun ?_
  intro j
  unfold F moment
  rw [integral_const_mul]
  ring

theorem exp_le {x w r b : ℝ} (hx : |x| ≤ r) (hw : |w| ≤ b) :
    exp (x*w-w^2/2) ≤ exp (r*b) := by
  apply Real.exp_le_exp.mpr
  exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))).trans
    ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hx hw (abs_nonneg _) ((abs_nonneg _).trans hx)))

theorem exp_integrable (hb : ∀ᵐ w ∂W, |w| ≤ b) (x : ℝ) :
    Integrable (fun w => exp (x*w-w^2/2)) W := by
  refine (integrable_const (exp (|x| * b))).mono' (by fun_prop) ?_
  filter_upwards [hb] with w hw
  rw [norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le le_rfl hw

theorem df (hb : ∀ᵐ w ∂W, |w| ≤ b) (x : ℝ) :
    HasDerivAt (f W) (∫ w, w*exp (x*w-w^2/2) ∂W) x := by
  let F := fun t w : ℝ => exp (t*w-w^2/2)
  let G := fun t w : ℝ => w * exp (t*w-w^2/2)
  have hm : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) W :=
    Eventually.of_forall (by intro; unfold F; fun_prop)
  have hb' : ∀ᵐ w ∂W, ∀ t ∈ Metric.ball x 1, ‖G t w‖ ≤ b * exp ((|x|+1)*b) := by
    filter_upwards [hb] with w hw
    intro t ht
    have hx : |t| ≤ |x|+1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_add_le (t-x) x, show |t-x+x|=|t| by ring_nf]
    unfold G
    rw [norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul hw (exp_le hx hw) (exp_pos _).le ((abs_nonneg _).trans hw)
  have hd : ∀ᵐ w ∂W, ∀ t ∈ Metric.ball x 1, HasDerivAt (fun t => F t w) (G t w) t := by
    filter_upwards with w
    intro t _
    exact ((((hasDerivAt_id' t).mul_const w).sub_const (w^2/2)).exp).congr_deriv
      (by unfold G; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F':=G)
    (Metric.ball_mem_nhds x one_pos) hm (exp_integrable hb x) (by unfold G; fun_prop)
    hb' (integrable_const _) hd).2.sub_const 1

theorem expansion (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) (x : ℝ) :
    HasSum (fun j => moment W (j+2) / (j+2).factorial * H (j+2) x) (f W x) := by
  apply (hasSum_nat_add_iff (f:=fun j => moment W j / j.factorial * H j x) 2).mpr
  simpa [Finset.sum_range_succ,f,moment,H,hc] using averaged_generating hb 0 x

theorem dexpansion (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) (x : ℝ) :
    HasSum (fun j => moment W (j+2) / (j+1).factorial * H (j+1) x) (deriv (f W) x) := by
  apply (hasSum_nat_add_iff (f:=fun j => moment W (j+1) / j.factorial * H j x) 1).mpr
  rw [(df hb x).deriv]
  simpa [moment,hc] using averaged_generating hb 1 x

theorem dremain (hb : ∀ᵐ w ∂W, |w| ≤ b) (n : ℕ) (x : ℝ) :
    HasDerivAt (remain W n)
      (deriv (f W) x - deriv (fun t => (segment W 0 n).eval t) x) x :=
  (df hb x).differentiableAt.hasDerivAt.sub
    (dsegment W 0 n x).differentiableAt.hasDerivAt

theorem segment_tendsto (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) (n : ℕ) (x : ℝ) :
    Tendsto (fun k => (segment W n k).eval x) atTop (𝓝 (remain W n x)) := by
  simp_rw [segment_eval]
  apply HasSum.tendsto_sum_nat
  apply (hasSum_nat_add_iff
    (f:=fun j => moment W (j+2) / (j+2).factorial * H (j+2) x) n).mpr
  simpa [remain,segment_eval] using expansion hb hc x

theorem dsegment_tendsto (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0) (n : ℕ) (x : ℝ) :
    Tendsto (fun k => deriv (fun t => (segment W n k).eval t) x)
      atTop (𝓝 (deriv (remain W n) x)) := by
  simp_rw [(dremain hb n x).deriv,dsegment_eval]
  apply HasSum.tendsto_sum_nat
  apply (hasSum_nat_add_iff
    (f:=fun j => moment W (j+2) / (j+1).factorial * H (j+1) x) n).mpr
  simpa using dexpansion hb hc x

theorem jensen (hb : ∀ᵐ w ∂W, |w| ≤ b) (hc : (∫ w, w ∂W) = 0)
    (hv : moment W 2 ≤ v) (x : ℝ) : exp (-v/2) ≤ 1 + f W x := by
  have h₁ := (show Integrable (fun w => w) W by simpa using power_integrable hb 1).const_mul x
  have h₂ := (power_integrable hb 2).div_const 2
  have h₃ := (h₁.sub h₂).add (integrable_const (v/2))
  have he := integral_mono ((h₃.add (integrable_const 1)).const_mul (exp (-v/2)))
    (exp_integrable hb x) (fun w => show exp (-v/2) * (x*w-w^2/2+v/2+1) ≤ exp (x*w-w^2/2) from by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring)
  rw [integral_const_mul,integral_add' h₃ (integrable_const _),
    integral_add' (h₁.sub h₂) (integrable_const _),integral_sub' h₁ h₂,
    integral_const_mul,hc,integral_div] at he
  simp only [integral_const,probReal_univ,one_smul,mul_zero] at he
  unfold f
  rw [add_comm,sub_add_cancel]
  unfold moment at hv
  exact le_trans (le_mul_of_one_le_right (exp_pos _).le (by linarith)) he

#print axioms jensen
#print axioms expansion
#print axioms dexpansion
#print axioms dsegment_tendsto
end AppendixF.Spread
