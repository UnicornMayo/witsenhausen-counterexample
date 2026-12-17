import MStrictWeak
import MStrictStation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Strictly ordered actions rule out a nonconstant analytic response that
annihilates all derivative tests, even when the sender has jumps. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry Filter
set_option maxHeartbeats 1300000

variable {T b : ℝ → ℝ} {α β : ℝ}

/-- Strict ordering pulls back a finite level set to a finite set of
ranks. It cannot contain almost all of a nonempty rank interval. -/
theorem unique_on_ranks (hT : StrictMonoOn T (Icc α β)) (hb : AnalyticOnNhd ℝ b univ)
    (hab : α < β) {c : ℝ} (he : ∀ᵐ u, u ∈ Ioo α β → b (T u) = c) :
    ∀ s, b s = c := by
  rcases hb.eqOn_or_eventually_ne_of_preconnected (analyticOnNhd_const (v := c))
    isPreconnected_univ with h|h
  · exact fun s => h (mem_univ s)
  have hdisc : {x | b x ≠ c} ∈ codiscreteWithin (Icc (T α) (T β)) :=
    codiscreteWithin_mono (subset_univ _) h
  have hf := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hdisc
  let E := {u | u ∈ Ioo α β ∧ b (T u) = c}
  have hsub : T '' E ⊆ Icc (T α) (T β) \ {x | b x ≠ c} := by
    rintro _ ⟨u,⟨hu,he'⟩,rfl⟩
    have hu' := Ioo_subset_Icc_self hu
    exact ⟨⟨hT.monotoneOn (left_mem_Icc.mpr hab.le) hu' hu'.1,
      hT.monotoneOn hu' (right_mem_Icc.mpr hab.le) hu'.2⟩, fun h' => h' he'⟩
  have hfin : E.Finite := (hf.subset hsub).of_finite_image
    (hT.injOn.mono fun _ hx => Ioo_subset_Icc_self hx.1)
  have hnull : volume (Ioo α β) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (hfin.measure_zero volume) (ae_iff.mp he))
    intro u hu
    by_cases hh : b (T u) = c
    · exact Or.inl ⟨hu,hh⟩
    exact Or.inr (fun h' => hh (h' hu))
  rw [Real.volume_Ioo] at hnull
  exact False.elim ((ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull)

theorem analytic_unique (hT : StrictMonoOn T U) (hb : AnalyticOnNhd ℝ b univ)
    (ha : 0 < α) (hab : α < β) (hb1 : β < 1)
    (ht : ∀ h : ℝ → ℝ, Test (Ioo α β) h → (∫ u in U, deriv h u * b (T u)) = 0) :
    ∀ s, b s = b 0 := by
  obtain ⟨p,hap,hp⟩ := exists_between hab
  obtain ⟨q,hpq,hqb⟩ := exists_between hp
  have hU : Ioo α β ⊆ U := fun _ hx => ⟨ha.trans hx.1,hx.2.trans hb1⟩
  have hI : Icc p q ⊆ U := fun _ hx => hU ⟨hap.trans_le hx.1,hx.2.trans_lt hqb⟩
  have hm := hT.mono hI
  have hi : IntegrableOn (fun u => b (T u)) (Icc p q) := by
    have hc := continuousOn_univ.mp hb.continuousOn
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (T p) (T q)) hc.continuousOn
    have hti : IntegrableOn T (Icc p q) := hm.monotoneOn.integrableOn_isCompact isCompact_Icc
    apply Integrable.mono' (integrableOn_const (C := C) measure_Icc_lt_top.ne)
      (hc.comp_aestronglyMeasurable hti.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hC (T u) ⟨hm.monotoneOn (left_mem_Icc.mpr hpq.le) hu hu.1,
      hm.monotoneOn hu (right_mem_Icc.mpr hpq.le) hu.2⟩
  obtain ⟨c,he⟩ := weak_const hap hpq hqb hU hi ht
  have h := unique_on_ranks hm hb hpq he
  exact fun s => (h s).trans (h 0).symm

#print axioms unique_on_ranks
#print axioms analytic_unique
end MainPaper.Strict
