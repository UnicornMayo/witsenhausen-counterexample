import MResponseMove

noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology
set_option maxHeartbeats 1700000

def increment (T F : ℝ → ℝ) (u z ε : ℝ) :=
  ∫ t in window u z ε, F (side T u z ε) - F (T t)

variable {ι : Type} [Fintype ι] {T F : ℝ → ℝ} {u z : ι → ℝ} {ε : ℝ}

theorem moved_mem (h : MemLp T 2 R) (u z : ι → ℝ) (ε : ℝ) :
    MemLp (moved T u z ε) 2 R := by
  refine h.add ?_
  exact memLp_finsetSum _ (fun i _ =>
    ((memLp_const (side T (u i) (z i) ε)).sub h).indicator measurableSet_Ioo)

theorem law_diff (hm : Measurable T) (hi : Injective u) (h : Apart u z ε)
    (hw : ∀ i, window (u i) (z i) ε ⊆ U) (hf : Measurable F)
    (hint : ∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ], Integrable F μ) :
    (∫ s, F s ∂law T u z ε) - (∫ s, F s ∂R.map T) =
      ∑ i, increment T F (u i) (z i) ε := by
  have hm' := moved_meas hm u z ε
  have hj : Integrable (fun t => F (T t)) R := (hint (R.map T)).comp_measurable hm
  have hk : Integrable (fun t => F (moved T u z ε t)) R :=
    (hint (R.map (moved T u z ε))).comp_measurable hm'
  have hd (i : ι) : Integrable (delta T F (u i) (z i) ε) R :=
    ((integrable_const _).sub hj).indicator measurableSet_Ioo
  rw [law,integral_map hm'.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable, ← integral_sub hk hj]
  simp_rw [difference T F hi h]
  rw [integral_finsetSum _ (fun i _ => hd i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, (window (u i) (z i) ε).indicator (fun t => F (side T (u i) (z i) ε) - F (T t)) x ∂R) = _
  rw [integral_indicator (show MeasurableSet (window (u i) (z i) ε) from measurableSet_Ioo),R,
      Measure.restrict_restrict_of_subset (hw i)]
  rfl

theorem left_tendsto {t : ℝ} (hm : MonotoneOn T U) (ht : t ∈ U) :
    Tendsto T (𝓝[<] t) (𝓝 (leftLim T t)) := by
  have hs := left_lub hm ht
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨_,⟨x,hx,rfl⟩,hax⟩ := hs.exists_between ha
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hax.1.trans_le (hm ⟨hx.1,hx.2.trans ht.2⟩
      ⟨hx.1.trans hy.1,hy.2.trans ht.2⟩ hy.1.le)
  intro b hb
  filter_upwards [Ioo_mem_nhdsLT ht.1] with y hy
  exact (hs.1 ⟨y,hy,rfl⟩).trans_lt hb

theorem increment_bound {t v C : ℝ}
    (hb : ∀ x ∈ window t v ε, |F (side T t v ε) - F (T x)| ≤ C) :
    |increment T F t v ε / ε| ≤ C * |v| ∨ ε = 0 := by
  by_cases he : ε = 0
  · exact Or.inr he
  left
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := window t v ε) (f := fun x => F (side T t v ε) - F (T x))
    (by rw [window,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hb
  rw [Real.norm_eq_abs,window_mass] at h
  rw [abs_div,div_le_iff₀ (abs_pos.mpr he)]
  exact h.trans_eq (by ring)

#print axioms moved_mem
#print axioms law_diff
#print axioms left_tendsto
end MainPaper.Response
