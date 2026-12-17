import EEndMillsPoly

/-! Relative tail error below 4 × 10⁻⁸ on x ≥ -3 in initial-state
coordinates. The proof compares derivatives from the right endpoint
at infinity. -/
noncomputable section
namespace AppendixE.End.Ref.Mid.Mills
open Real Set Filter Topology MeasureTheory AppendixD.Bayes
set_option maxHeartbeats 2600000

def arg (x : ℝ) := x/5+0.6
def approx (x : ℝ) := 5*γ x*(p (arg x)/q (arg x))
def delta (x : ℝ) := γ x*(residual (arg x)/(q (arg x))^2)

theorem derivative {x : ℝ} (hx : -3 ≤ x) : HasDerivAt approx (delta x) x := by
  have hp : 0 ≤ arg x := by unfold arg;linarith
  have hq := positive hp
  have hs : HasDerivAt arg (1/5) x := ((hasDerivAt_id' x).div_const 5).add_const _
  have hh := ((deriv_p _).div (deriv_q _) hq.ne').comp x hs
  refine (((d_gamma x).const_mul 5).mul hh).congr_deriv ?_
  simp only [Function.comp_apply,Pi.div_apply]
  unfold delta residual
  rw [show arg x-0.6=x/5 by unfold arg; ring]
  field_simp
  ring

theorem tends : Tendsto approx atTop (𝓝 0) := by
  have h₀ : Tendsto γ atTop (𝓝 0) := by
    have ht := ((NormalTail.limit_raw 0).comp (tendsto_id.atTop_div_const
      (by norm_num : (0:ℝ) < 5))).div_const (5:ℝ)
    unfold γ AppendixD.Force.gamma
    simp_rw [AppendixD.Switch.phi_eq]
    simpa only [NormalTail.raw,pow_zero,one_mul,Function.comp_def,id_eq,zero_div] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (show Tendsto (fun x => 5*γ x*3) atTop (𝓝 0) by
      simpa using ((h₀.const_mul 5).mul_const 3))
  · filter_upwards [eventually_ge_atTop (-3:ℝ)] with x hx
    have hp : 0 ≤ arg x := by unfold arg;linarith
    exact mul_nonneg (mul_nonneg (by norm_num) (AppendixD.Force.gamma_pos x).le)
      (div_nonneg (pbound hp).1 (positive hp).le)
  filter_upwards [eventually_ge_atTop (-3:ℝ)] with x hx
  have hp : 0 ≤ arg x := by unfold arg;linarith
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (positive hp)).mpr (pbound hp).2)
    (mul_nonneg (by norm_num) (AppendixD.Force.gamma_pos x).le)

theorem tendtail : Tendsto tail atTop (𝓝 0) := by
  have ht := tendsto_integral_Ioi_zero (μ:=source) (f:=fun _ => (1:ℝ)) (b:=id) tendsto_id
  unfold tail
  simpa only [id_eq,setIntegral_const,smul_eq_mul,mul_one] using ht

theorem order {x : ℝ} (hx : -3 ≤ x) {f g u v : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (hd : ∀ y ∈ Ici x, HasDerivAt f (u y) y)
    (he : ∀ y ∈ Ici x, HasDerivAt g (v y) y)
    (hh : ∀ y, -3 ≤ y → v y ≤ u y) : f x ≤ g x := by
  have h (y : ℝ) (hy : y ∈ Ici x) :
      HasDerivAt (fun t => f t-g t) (u y-v y) y := (hd y hy).sub (he y hy)
  have hm : MonotoneOn (fun t => f t-g t) (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (h y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (h y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hy' : y ∈ Ici x := interior_subset hy
    rw [(h y hy').deriv]
    exact sub_nonneg.mpr (hh y (hx.trans hy'))
  have ht : Tendsto (fun t => f t-g t) atTop (𝓝 0) := by simpa using hf.sub hg
  apply sub_nonpos.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hm (mem_Ici.mpr le_rfl) hy hy

theorem ratio {x : ℝ} (hx : -3 ≤ x) :
    0.99999996*tail x ≤ approx x ∧ approx x ≤ 1.00000004*tail x := by
  constructor
  · refine order hx (u:=fun y => 0.99999996*(-γ y)) (v:=delta)
      (by simpa using tendtail.const_mul 0.99999996) tends
      (fun y _ => (d_tail y).const_mul _) (fun _ h => derivative (hx.trans h)) ?_
    intro y hy
    have hp : 0 ≤ arg y := by unfold arg;linarith
    have hv := (div_le_iff₀ (pow_pos (positive hp) 2)).mpr (der_upper hp)
    unfold delta
    linarith only [mul_le_mul_of_nonneg_left hv (AppendixD.Force.gamma_pos y).le]
  refine order hx (u:=delta) (v:=fun y => 1.00000004*(-γ y)) tends
    (by simpa using tendtail.const_mul 1.00000004)
    (fun _ h => derivative (hx.trans h)) (fun y _ => (d_tail y).const_mul _) ?_
  intro y hy
  have hp : 0 ≤ arg y := by unfold arg;linarith
  have hv := (le_div_iff₀ (pow_pos (positive hp) 2)).mpr (der_lower hp)
  unfold delta
  linarith only [mul_le_mul_of_nonneg_left hv (AppendixD.Force.gamma_pos y).le]

#print axioms ratio
end AppendixE.End.Ref.Mid.Mills
