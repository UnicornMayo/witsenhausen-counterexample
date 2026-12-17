import MStrictEnergy

/-! Pullback to action levels on an interior rank interval. Half-open
intervals count each jump at its upper rank. The positive minimum of
the energy density controls the pullback even at such atoms. -/

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry
set_option maxHeartbeats 1600000

private theorem toLp_sq {ν : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖^2 = ∫ x, f x ^ 2 ∂ν := by
  rw [Budget.lp_sq]
  exact integral_congr_ae (hf.coeFn_toLp.pow_const 2)

private theorem dual_estimate {ν : Measure ℝ} [IsFiniteMeasure ν] {f D : ℝ → ℝ}
    (hf : MemLp f 2 ν) (hD : Continuous D) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂ν, |D s| ≤ M) :
    |∫ s, f s * D s ∂ν| ≤ ‖hf.toLp f‖ * (Real.sqrt (ν.real univ) * M) := by
  have hd : MemLp D 2 ν := MemLp.of_bound hD.aestronglyMeasurable M hb
  have he : (∫ s, f s * D s ∂ν) = inner ℝ (hf.toLp f) (hd.toLp D) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hd.coeFn_toLp] with s hs ht
    rw [Real.inner_apply, hs, ht]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [toLp_sq, mul_pow, Real.sq_sqrt measureReal_nonneg]
  have ht : ∀ᵐ s ∂ν, D s ^ 2 ≤ M^2 := by
    filter_upwards [hb] with s hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  simpa only [integral_const, smul_eq_mul] using
    integral_mono_ae hd.integrable_sq (integrable_const (M^2)) ht

namespace Regular
variable {a α β : ℝ} {Q T : ℝ → ℝ} (b : Regular Q T a)
include b

theorem inverse_law (ha : α ∈ U) (hb : β ∈ U) :
    (dT T).restrict (Ioc α β) = (volume.restrict (Ioc (T α) (T β))).map (r T) := by
  have hs : Ioc α β ⊆ U := Ioc_subset_Icc_self.trans (segment ha hb)
  have he : r T ⁻¹' Ioc α β = Ioc (T α) (T β) := by
    ext s
    simp only [mem_preimage, mem_Ioc, ← not_le, r_le b.ordered b.right ha,
      r_le b.ordered b.right hb]
  rw [dT, Measure.restrict_restrict_of_subset hs, Measure.restrict_map
    (r_mono T).measurable measurableSet_Ioc, he]

theorem inverse_sq (ha : α ∈ U) (hb : β ∈ U) (hab : α < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : ℝ → ℝ) (hf : MemLp f 2 (rankMeasure a Q T)), Measurable f →
      MemLp (f ∘ r T) 2 (volume.restrict (Ioc (T α) (T β))) ∧
      (∫ s in Ioc (T α) (T β), f (r T s)^2) ≤ c⁻¹ * ‖hf.toLp f‖^2 := by
  have hs := segment ha hb
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (b.continuous.mono hs)
  let c := a * deriv Q u
  have hc : 0 < c := mul_pos b.pos (b.smooth _ (hs hu)).2
  refine ⟨c,hc,fun f hf hm ↦ ?_⟩
  let W := fun x ↦ a * deriv Q x * f x ^ 2
  have hw : Integrable W (dT T) := b.int_energy hf
  have hn : 0 ≤ᵐ[dT T] W := by
    filter_upwards [dT_ae T] with x hx
    exact mul_nonneg (mul_pos b.pos (b.smooth x hx).2).le (sq_nonneg _)
  have ht : ∀ᵐ x ∂(dT T).restrict (Ioc α β), f x^2 ≤ c⁻¹ * W x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmin (Ioc_subset_Icc_self hx)) b.pos.le) (sq_nonneg _)
  have hi : IntegrableOn (fun x ↦ f x^2) (Ioc α β) (dT T) :=
    (hw.restrict.const_mul c⁻¹).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _) ht
  have he : (∫ x in Ioc α β, f x^2 ∂dT T) ≤ c⁻¹ * ‖hf.toLp f‖^2 := by
    refine (integral_mono_ae hi (hw.restrict.const_mul c⁻¹) ht).trans ?_
    rw [integral_const_mul, b.energy_eq hf]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hw hn) (inv_nonneg.mpr hc.le)
  rw [b.inverse_law ha hb, integral_map (r_mono T).measurable.aemeasurable
    (hm.pow_const 2).aestronglyMeasurable] at he
  refine ⟨?_,he⟩
  rw [← memLp_map_measure_iff hm.aestronglyMeasurable (r_mono T).measurable.aemeasurable,
    ← b.inverse_law ha hb]
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi

theorem inverse_bound (ha : α ∈ U) (hb : β ∈ U) (hab : α < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (hf : MemLp f 2 (rankMeasure a Q T))
      (_hm : Measurable f) (D : ℝ → ℝ) (M : ℝ), Continuous D → 0 ≤ M →
      (∀ s ∈ Icc (T α) (T β), |D s| ≤ M) →
      |∫ s in Ioc (T α) (T β), f (r T s) * D s| ≤ C * ‖hf.toLp f‖ * M := by
  obtain ⟨c,hc,h⟩ := b.inverse_sq ha hb hab
  let ν : Measure ℝ := volume.restrict (Ioc (T α) (T β))
  have hn : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  refine ⟨Real.sqrt c⁻¹ * Real.sqrt (ν.real univ), by positivity, ?_⟩
  intro f hf hm D M hD hM hb'
  obtain ⟨hi,he⟩ := h f hf hm
  have hnorm : ‖hi.toLp (f ∘ r T)‖ ≤ Real.sqrt c⁻¹ * ‖hf.toLp f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [toLp_sq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
    exact he
  have hd : ∀ᵐ s ∂ν, |D s| ≤ M :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hb' s (Ioc_subset_Icc_self hs)
  refine (dual_estimate (ν := ν) hi hD hM hd).trans ?_
  refine (mul_le_mul_of_nonneg_right hnorm (show 0 ≤ Real.sqrt (ν.real univ) * M by positivity)).trans_eq ?_
  ring

#print axioms MainPaper.Strict.Regular.inverse_bound
end Regular
end MainPaper.Strict
