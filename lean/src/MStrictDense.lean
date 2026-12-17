import MStrictBase
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Local density in the rank space. Even if the rank measure has infinite
mass near the endpoints, a square-integrable function is integrable on
each compact subset of the open interval. Annihilation by smooth tests
therefore characterizes the orthogonal complement on the open set. -/

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set Bornology
open scoped ContDiff
set_option maxHeartbeats 1300000

variable {m : Measure ℝ} {O : Set ℝ}

theorem test_mem (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤)
    {f : ℝ → ℝ} (hf : Test O f) : MemLp f 2 m := by
  have hk : IsCompact (tsupport f) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_tsupport _, hb.subset hf.2⟩
  have := isFiniteMeasure_restrict.mpr (hc hk hf.2)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  have hi : MemLp f 2 (m.restrict (tsupport f)) := by
    apply MemLp.of_bound hf.1.continuous.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact hC x hx
  have ht := (memLp_indicator_iff_restrict hk.measurableSet).mpr hi
  rwa [indicator_eq_self.mpr (subset_tsupport f)] at ht

/-- Equivalence classes admitting a continuously differentiable test representative. -/
def testSpace (m : Measure ℝ) (O : Set ℝ) : Submodule ℝ (Lp ℝ 2 m) where
  carrier := {g | ∃ f : ℝ → ℝ, Test O f ∧ ⇑g =ᵐ[m] f}
  zero_mem' := ⟨0, ⟨contDiff_const, by rw [tsupport_zero]; exact empty_subset _⟩, Lp.coeFn_zero ℝ 2 m⟩
  add_mem' := by
    rintro g h ⟨f, hf, he⟩ ⟨j, hj, he'⟩
    refine ⟨f+j, ⟨hf.1.add hj.1, (tsupport_add f j).trans (union_subset hf.2 hj.2)⟩, ?_⟩
    exact (Lp.coeFn_add g h).trans (he.add he')
  smul_mem' := by
    rintro c g ⟨f, hf, he⟩
    refine ⟨fun x ↦ c * f x, ⟨contDiff_const.mul hf.1, ?_⟩, ?_⟩
    · exact (tsupport_mul_subset_right (f := fun _ ↦ c) (g := f)).trans hf.2
    · filter_upwards [Lp.coeFn_smul c g, he] with x hx hx'
      rw [hx, Pi.smul_apply, hx', smul_eq_mul]

theorem orthogonal_zero (ho : IsOpen O) (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤)
    {v : Lp ℝ 2 m} (hv : v ∈ (testSpace m O)ᗮ) : ∀ᵐ x ∂m, x ∈ O → v x = 0 := by
  have hi : LocallyIntegrableOn v O m := by
    apply (locallyIntegrableOn_iff ho.isLocallyClosed).mpr
    intro K hK hk
    have := isFiniteMeasure_restrict.mpr (hc hk hK)
    exact ((Lp.memLp v).restrict K).integrable (by norm_num)
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
  intro f hf _ hs
  have ht : Test O f := ⟨hf.of_le (by simp), hs⟩
  have hm := test_mem hb hc ht
  have hin : hm.toLp f ∈ testSpace m O := ⟨f, ht, hm.coeFn_toLp⟩
  have he := ((testSpace m O).mem_orthogonal v).mp hv _ hin
  rw [L2.inner_def] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, smul_eq_mul]

theorem mem_testClosure (ho : IsOpen O) (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤)
    (g : Lp ℝ 2 m) (hs : ∀ᵐ x ∂m, x ∉ O → g x = 0) :
    g ∈ (testSpace m O).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro v hv
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [orthogonal_zero ho hb hc hv, hs] with x hx hy
  by_cases h : x ∈ O
  · simp only [hx h, inner_zero_left, Pi.zero_apply]
  · simp only [hy h, inner_zero_right, Pi.zero_apply]

theorem approx {m : Measure ℝ} [SFinite m] {O : Set ℝ} (ho : IsOpen O) (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤)
    (g : Lp ℝ 2 m) (hs : ∀ᵐ x ∂m, x ∉ O → g x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : ℝ → ℝ) (_ : Test O f) (hf : MemLp f 2 m), ‖hf.toLp f - g‖ < ε := by
  have h := mem_testClosure ho hb hc g hs
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at h
  obtain ⟨v, ⟨f,ht,hv⟩, hd⟩ := h ε he
  have hm := test_mem hb hc ht
  refine ⟨f,ht,hm,?_⟩
  have he' : hm.toLp f = v := Lp.ext (hm.coeFn_toLp.trans hv.symm)
  rw [he', ← dist_eq_norm, dist_comm]
  exact hd

#print axioms MainPaper.Strict.test_mem
#print axioms MainPaper.Strict.approx
end MainPaper.Strict
