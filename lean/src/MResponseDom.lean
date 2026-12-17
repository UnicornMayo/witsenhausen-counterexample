import MResponseResidual
import MResponseRiskBound

/-! The Gaussian bounds used for simultaneous switch perturbations.
A single compact rank interval contains all switches and, eventually,
all changed ranks. The lower bound also covers an empty switch family. -/
noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology
open AppendixF Real
set_option maxHeartbeats 1900000

variable {ι : Type} [Fintype ι] {a : ℝ} {Q T : ℝ → ℝ} {u z : ι → ℝ}
variable {α β ε M : ℝ}

private theorem local_range (b : Regular Q T a) (ha : α ∈ U) (hb : β ∈ U)
    {x : ℝ} (hx : x ∈ Ioo α β) (hl : |T α| ≤ M) (hr : |T β| ≤ M)
    (d ε : ℝ) : |T x| ≤ M ∧ |side T x d ε| ≤ M := by
  have hu : x ∈ U := ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have hlo : -M ≤ leftLim T x :=
    (abs_le.mp hl).1.trans ((left_lub b.ordered hu).1 ⟨α,⟨ha.1,hx.1⟩,rfl⟩)
  have hhi : T x ≤ M := (b.ordered hu hb hx.2.le).trans (abs_le.mp hr).2
  have htx := abs_le.mpr ⟨hlo.trans (left_le b.ordered hu), hhi⟩
  refine ⟨htx, ?_⟩
  rw [side]
  split
  · exact abs_le.mpr ⟨hlo, (left_le b.ordered hu).trans hhi⟩
  exact htx

private theorem local_mass (b : Regular Q T a) (hi : Injective u)
    (ha : α ∈ U) (hb : β ∈ U) (hab : α < β) (hu : ∀ i, u i ∈ Ioo α β)
    (hl : |T α| ≤ M) (hr : |T β| ≤ M) (he : Apart u z ε) :
    β - α ≤ (law T u z ε).real (Icc (-M) M) := by
  have hsub : Ioo α β ⊆ U := Ioo_subset_Ioo ha.1.le hb.2.le
  have hin : Ioo α β ⊆ moved T u z ε ⁻¹' Icc (-M) M := by
    intro x hx
    change moved T u z ε x ∈ Icc (-M) M
    by_cases h : ∃ i, x ∈ window (u i) (z i) ε
    · obtain ⟨i,hx'⟩ := h
      rw [moved_inside T hi he hx']
      exact abs_le.mp (local_range b ha hb (hu i) hl hr (z i) ε).2
    push Not at h
    rw [moved_off T h]
    exact abs_le.mp (local_range b ha hb hx hl hr 0 ε).1
  have hmass : R.real (Ioo α β) = β - α := by
    rw [Measure.real, R, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [← hmass, law, Measure.real, Measure.real,
    Measure.map_apply (moved_meas b.signal u z ε) measurableSet_Icc]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hin)

private theorem residual_bound (b : Regular Q T a)
    (ha : α ∈ U) (hb : β ∈ U) (hu : ∀ i, u i ∈ Ioo α β)
    (hl : |T α| ≤ M) (hr : |T β| ≤ M)
    (hw : ∀ i, window (u i) (z i) ε ⊆ Ioo α β) (he : ε ≠ 0)
    {C : ℝ} (hk : ∀ s, |s| ≤ M → ∀ y, |K (R.map T) s y| ≤ C * exp (-(3/8)*y^2))
    (y : ℝ) :
    |(∑ i, increment T (fun s => K (R.map T) s y) (u i) (z i) ε) / ε| ≤
      (2*C*(∑ i, |z i|) + 1) * exp (-(3/8)*y^2) := by
  let E := exp (-(3/8)*y^2)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (2*C*E)*|z i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine Or.resolve_right (increment_bound ?_) he
      intro x hx
      have hs := (local_range b ha hb (hu i) hl hr (z i) ε).2
      have ht := (local_range b ha hb (hw i hx) hl hr (z i) ε).1
      refine (abs_sub _ _).trans ((add_le_add (hk _ hs y) (hk _ ht y)).trans ?_)
      unfold E
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      unfold E
      linarith only [exp_pos (-(3/8)*y^2)]

theorem dom (b : Regular Q T a) (hi : Injective u)
    (hu : ∀ i, u i ∈ U) (z : ι → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ᶠ ε in 𝓝[≠] 0, ∀ y, c * exp (-(9/16)*y^2) ≤ Mix.p (law T u z ε) y) ∧
      (∀ᶠ ε in 𝓝[≠] 0, ∀ y,
        |(Mix.p (law T u z ε) y * (Mix.g (law T u z ε) y - Mix.g (R.map T) y)) / ε| ≤
          C * exp (-(3/8)*y^2)) := by
  obtain ⟨α,β,ha,hb,hab,hsub⟩ := surround (Set.finite_range u).isCompact
    (Set.range_subset_iff.mpr hu)
  have hx (i : ι) : u i ∈ Ioo α β := hsub (Set.mem_range_self i)
  let M := max |T α| |T β|
  have hl : |T α| ≤ M := le_max_left _ _
  have hr : |T β| ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (abs_nonneg _).trans hl
  obtain ⟨B,hB,hk⟩ := kernel_upper (law_ne b.signal) hM
  have hap : ∀ᶠ ε in 𝓝[≠] 0, Apart u z ε := (apart_small u z).filter_mono nhdsWithin_le_nhds
  have hpos := AppendixA.phi_pos 0
  have hlen : 0 < β - α := sub_pos.mpr hab
  refine ⟨AppendixA.phi 0 * exp (-5*M^2) * (β - α), 2*B*(∑ i, |z i|) + 1,
    by positivity, by positivity, ?_, ?_⟩
  · filter_upwards [hap] with ε he y
    exact density_interval _ (local_mass b hi ha hb hab hx hl hr he) y
  have hw := (local_small z hx).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hz : ∀ᶠ ε in 𝓝[≠] (0:ℝ), ε ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hap,hw,hz] with ε he hw' he' y
  have hU : Ioo α β ⊆ U := Ioo_subset_Ioo ha.1.le hb.2.le
  rw [residual_sum b.signal hi he (fun i => (hw' i).trans hU)]
  exact residual_bound b ha hb hx hl hr hw' he' hk y

#print axioms dom
end MainPaper.Response
