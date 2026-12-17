import MResponseVelocity
import MResponseGramSpike

noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology AppendixF
open AppendixA (phi)
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {a : ℝ} {Q T : ℝ → ℝ} (b : Regular Q T a)
  {u : ι → ℝ} (hi : Injective u) (hu : ∀ i, u i ∈ U) (z : ι → ℝ)

def first (T : ℝ → ℝ) (u z : ι → ℝ) (F : ℝ → ℝ) :=
  ∑ i, z i * (F (leftLim T (u i)) - F (T (u i)))

include b hi hu in
theorem derivative_law {F : ℝ → ℝ} (hc : Continuous F)
    (hint : ∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ], Integrable F μ) :
    Tendsto (fun ε => ((∫ s, F s ∂law T u z ε) - (∫ s, F s ∂R.map T)) / ε)
      (𝓝[≠] 0) (𝓝 (first T u z F)) := by
  have ht : Integrable (fun x => F (T x)) R :=
    (hint (R.map T)).comp_measurable b.signal
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    velocity b.ordered b.right (hu i) hc ht (z i))
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (apart_small u z),
    mem_nhdsWithin_of_mem_nhds (local_small z (α := 0) (β := 1) hu)] with ε he hw
  rw [law_diff b.signal hi he hw hc.measurable hint,Finset.sum_div]

include b hi hu in
theorem p_limit (y : ℝ) :
    Tendsto (fun ε => Mix.p (law T u z ε) y) (𝓝[≠] 0) (𝓝 (Mix.p (R.map T) y)) := by
  let F := fun s => phi (y-s)
  have hc : Continuous F := by unfold F phi; fun_prop
  have hf (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable F μ :=
    AppendixD.Bayes.lk_int measurable_id y
  have h := derivative_law b hi hu z hc hf
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h' := (he.mul h).add_const (Mix.p (R.map T) y)
  rw [zero_mul,zero_add] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he'
  rw [mul_div_cancel₀ _ (show ε ≠ 0 from he')]
  exact sub_add_cancel (Mix.p (law T u z ε) y) (Mix.p (R.map T) y)

def residual (T : ℝ → ℝ) (u z : ι → ℝ) (y : ℝ) :=
  first T u z (fun s => K (R.map T) s y)

include b hi hu in
theorem residual_limit (y : ℝ) :
    Tendsto (fun ε => (Mix.p (law T u z ε) y *
      (Mix.g (law T u z ε) y - Mix.g (R.map T) y)) / ε)
      (𝓝[≠] 0) (𝓝 (residual T u z y)) := by
  refine (derivative_law b hi hu z (kernel_cont (R.map T) y) (kernel_int _ _)).congr ?_
  intro ε
  unfold K
  rw [Mix.kernel_integral,Mix.kernel_integral,← Mix.g_mul (law_ne b.signal),
    ← Mix.g_mul (nonzero b.signal u z ε)]
  ring

theorem residual_ae (u z : ι → ℝ) :
    ⇑(∑ i, z i • W b u i) =ᵐ[obs (R.map T)] residual T u z :=
  combo_ae (W b u) (fun i => K (R.map T) (leftLim T (u i)) - K (R.map T) (T (u i)))
    z (fun _ => (Lp.coeFn_sub _ _).trans ((kernel_ae _ _).sub (kernel_ae _ _)))

#print axioms derivative_law
#print axioms p_limit
#print axioms residual_limit
#print axioms residual_ae
end MainPaper.Response
