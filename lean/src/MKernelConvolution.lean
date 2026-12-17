import FSpreadHermite
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Gaussian convolutions of measurable functions of at most quadratic growth.
For every order, a polynomial times the derivative tends to zero at infinity.
This gives an integrable bound uniform over a neighborhood of the shift. -/

noncomputable section
namespace MainPaper.Kernel
open MeasureTheory Filter Topology AppendixA AppendixE.Series AppendixF.Spread
set_option maxHeartbeats 1600000

private theorem psi_continuous (j : ℕ) : Continuous (ψ j) :=
  continuous_iff_continuousAt.mpr fun x ↦ (dpsi j x).continuousAt

theorem psi_decay (j : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, |ψ j x| * (1+x^2)^2 ≤ B := by
  let w := fun x : ℝ ↦ ψ j x * (1+x^2)^2
  have hw : Continuous w := (psi_continuous j).mul ((continuous_const.add
    (continuous_id'.pow 2)).pow 2)
  have hlim : Tendsto w (cocompact ℝ) (𝓝 0) := by
    let P : Polynomial ℝ := HP j * (1 + Polynomial.X^2)^2
    have hw' : w = fun x : ℝ ↦ phi x * P.eval x := by
      funext x
      dsimp only [w, ψ, P]
      rw [Polynomial.eval_mul, eval_HP, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
    rw [hw']
    exact (poly_good P).2
  have hsmall : ∀ᶠ x in cocompact ℝ, ‖w x‖ < 1 :=
    hlim.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨K,hK,hoff⟩ := mem_cocompact.mp hsmall
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max b 1,fun x ↦ ?_⟩
  have hbound : ‖w x‖ ≤ max b 1 := by
    by_cases hx : x ∈ K
    · exact le_max_of_le_left (hb _ hx)
    exact le_max_of_le_right (show ‖w x‖ < 1 from hoff hx).le
  simpa only [w, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (1+x^2))] using hbound

private theorem shift_quad (s u y : ℝ) (hu : u ∈ Metric.ball s 1) :
    1+y^2 ≤ (6+4*s^2) * (1+(y-u)^2) := by
  rw [Metric.mem_ball, Real.dist_eq] at hu
  have h : (u-s)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu.le 2
  nlinarith only [h, sq_nonneg (u-2*s), sq_nonneg (y-2*u), sq_nonneg (y-u),
    mul_nonneg (sq_nonneg s) (sq_nonneg (y-u))]

variable {f : ℝ → ℝ}

theorem conv_bound (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C*(1+x^2))
    (j : ℕ) (s : ℝ) :
    ∃ D : ℝ, ∀ y u : ℝ, u ∈ Metric.ball s 1 →
      ‖f y * ψ j (y-u)‖ ≤ D * (1+y^2)⁻¹ := by
  obtain ⟨C,hC,hf⟩ := hb
  obtain ⟨B,hB⟩ := psi_decay j
  let A := 6+4*s^2
  refine ⟨C*A^2*B, fun y u hu ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ C*(1+y^2) * |ψ j (y-u)| * (1+y^2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf y)
        (abs_nonneg _)) (by positivity)
    _ = C * |ψ j (y-u)| * (1+y^2)^2 := by ring
    _ ≤ C * |ψ j (y-u)| * (A * (1+(y-u)^2))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (shift_quad s u y hu) 2)
        (by positivity)
    _ = C*A^2 * (|ψ j (y-u)| * (1+(y-u)^2)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (by positivity)

private theorem conv_meas (hf : Measurable f) (j : ℕ) (s : ℝ) :
    Measurable (fun y ↦ f y * ψ j (y-s)) :=
  hf.mul ((psi_continuous j).measurable.comp (measurable_id.sub_const s))

theorem conv_int (hf : Measurable f) (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C*(1+x^2))
    (j : ℕ) (s : ℝ) : Integrable (fun y ↦ f y * ψ j (y-s)) volume := by
  obtain ⟨D,hD⟩ := conv_bound hb j s
  exact (integrable_inv_one_add_sq.const_mul D).mono' (conv_meas hf j s).aestronglyMeasurable
    (ae_of_all _ fun y ↦ hD y s (Metric.mem_ball_self one_pos))

theorem conv_deriv (hf : Measurable f) (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C*(1+x^2))
    (j : ℕ) (s : ℝ) : HasDerivAt (fun u ↦ ∫ y, f y * ψ j (y-u))
      (∫ y, f y * ψ (j+1) (y-s)) s := by
  obtain ⟨D,hD⟩ := conv_bound hb (j+1) s
  let F := fun u y : ℝ ↦ f y * ψ j (y-u)
  let G := fun u y : ℝ ↦ f y * ψ (j+1) (y-u)
  have hd : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball s 1, HasDerivAt (fun r ↦ F r y) (G u y) u := by
    filter_upwards with y
    intro u _
    have h := (dpsi j (y-u)).comp u ((hasDerivAt_id' u).const_sub y)
    exact (h.const_mul (f y)).congr_deriv (by simp [G])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun u ↦ (conv_meas hf j u).aestronglyMeasurable)
    (conv_int hf hb j s) (conv_meas hf (j+1) s).aestronglyMeasurable
    (ae_of_all _ hD) (integrable_inv_one_add_sq.const_mul D) hd).2

#print axioms MainPaper.Kernel.conv_int
#print axioms MainPaper.Kernel.conv_deriv

end MainPaper.Kernel
