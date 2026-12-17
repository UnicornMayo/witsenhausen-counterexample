import MResponseResidual

noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology
set_option maxHeartbeats 2200000

variable {T F : ℝ → ℝ} {u z ε : ℝ}

def baseline (T F : ℝ → ℝ) (u z ε : ℝ) :=
  if 0 < ε*z then F (T u) else F (leftLim T u)

theorem main_term (T F : ℝ → ℝ) (u z ε : ℝ) :
    (∫ _ in window u z ε, F (side T u z ε) - baseline T F u z ε) =
      ε * (z * (F (leftLim T u) - F (T u))) := by
  rw [setIntegral_const,smul_eq_mul,window_mass,← abs_mul,side,baseline]
  split
  · rename_i h
    rw [abs_of_pos h]
    ring
  rename_i h
  rw [abs_of_nonpos (not_lt.mp h)]
  ring

theorem error_bound {B : ℝ} (he : ε ≠ 0)
    (hi : IntegrableOn (fun x => F (T x)) (window u z ε))
    (hb : ∀ x ∈ window u z ε, |baseline T F u z ε - F (T x)| ≤ B) :
    |increment T F u z ε / ε - z * (F (leftLim T u) - F (T u))| ≤ B * |z| := by
  have hfin : IsFiniteMeasure (volume.restrict (window u z ε)) :=
    isFiniteMeasure_restrict.mpr (by rw [window,Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := window u z ε) (f := fun x => baseline T F u z ε - F (T x))
    (by rw [window,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hb
  rw [Real.norm_eq_abs,window_mass] at h
  have heq : increment T F u z ε - ε * (z * (F (leftLim T u) - F (T u))) =
      ∫ x in window u z ε, baseline T F u z ε - F (T x) := by
    have hi' : IntegrableOn (fun x => F (side T u z ε) - F (T x)) (window u z ε) :=
      (integrable_const _).sub hi
    rw [increment,← main_term,← integral_sub hi' (integrable_const _)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [div_sub' he,heq,abs_div,div_le_iff₀ (abs_pos.mpr he)]
  exact h.trans_eq (by ring)

theorem window_close (hm : MonotoneOn T U) (hr : ∀ x ∈ U, ContinuousWithinAt T (Ici x) x)
    (hu : u ∈ U) (hc : Continuous F) (z : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ ε in 𝓝 0, ∀ x ∈ window u z ε, |baseline T F u z ε - F (T x)| ≤ B := by
  have hl : Tendsto (fun x => F (T x)) (𝓝[<] u) (𝓝 (F (leftLim T u))) :=
    hc.continuousAt.tendsto.comp (left_tendsto hm hu)
  have hh : Tendsto (fun x => F (T x)) (𝓝[≥] u) (𝓝 (F (T u))) :=
    hc.continuousAt.tendsto.comp (hr u hu).tendsto
  obtain ⟨δ,hδ,h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl B hB
  obtain ⟨d,hd,h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hh B hB
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), |ε*z| < min δ d :=
    (show Continuous (fun ε : ℝ => |ε*z|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using lt_min hδ hd))
  filter_upwards [h] with ε he
  intro x hx
  unfold baseline
  split
  · rename_i hp
    rw [window,min_eq_left (le_add_of_nonneg_right hp.le),
      max_eq_right (le_add_of_nonneg_right hp.le)] at hx
    have hx' : dist x u < d := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2,(lt_min_iff.mp he).2,le_abs_self (ε*z)]
    rw [abs_sub_comm,← Real.dist_eq]
    exact (h₂ hx.1.le hx').le
  rename_i hp
  rw [window,min_eq_right (add_le_of_nonpos_right (not_lt.mp hp)),
    max_eq_left (add_le_of_nonpos_right (not_lt.mp hp))] at hx
  have hx' : dist x u < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    linarith [hx.1,(lt_min_iff.mp he).1,neg_le_abs (ε*z)]
  rw [abs_sub_comm,← Real.dist_eq]
  exact (h₁ hx.2 hx').le

theorem velocity (hm : MonotoneOn T U) (hr : ∀ x ∈ U, ContinuousWithinAt T (Ici x) x)
    (hu : u ∈ U) (hc : Continuous F) (hi : Integrable (fun x => F (T x)) R) (z : ℝ) :
    Tendsto (fun ε => increment T F u z ε / ε) (𝓝[≠] 0)
      (𝓝 (z * (F (leftLim T u) - F (T u)))) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let B := η/(|z|+1)
  have hB : 0 < B := by unfold B; positivity
  have he : B * |z| < η := by
    unfold B
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hwin := local_small (fun _ : Unit => z) (u := fun _ => u)
    (α := 0) (β := 1) (fun _ => hu)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hwin,
    mem_nhdsWithin_of_mem_nhds (window_close hm hr hu hc z hB),
    self_mem_nhdsWithin] with ε hw hb hn
  rw [Real.dist_eq]
  exact (error_bound hn ((show IntegrableOn (fun x => F (T x)) U volume from hi).mono_set (hw ())) hb).trans_lt he

#print axioms velocity
end MainPaper.Response
