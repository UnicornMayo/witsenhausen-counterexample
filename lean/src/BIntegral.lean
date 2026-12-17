import BBridge
import BOverlapChain
import BComponents
import SourceMeasure

/-! Actual source integral and the comparison for every measurable estimator of
at most linear growth. The numerical Appendix C estimates enter separately. -/
noncomputable section
namespace AppendixB
open AppendixA AppendixC.Source Set MeasureTheory ProbabilityTheory
set_option maxHeartbeats 1600000
variable {g : ℝ → ℝ} {n : ℕ}

def restrictedValue (g : ℝ → ℝ) := ∫ x, H g x ∂sourceMeasure

theorem value_integrable (hg : Estimator g) : Integrable (H g) sourceMeasure :=
  (value_continuous hg).integrableOn_Icc

theorem sender_bound (hg : Estimator g) (S : ℝ → ℝ)
    (hc : Integrable (fun x => cost g x (S x)) (gaussianReal 0 25)) :
    restrictedValue g ≤ ∫ x, cost g x (S x) ∂gaussianReal 0 25 := by
  unfold restrictedValue
  exact (integral_mono (value_integrable hg) hc.integrableOn (fun x => value_le hg x (S x))).trans
    (setIntegral_le_integral hc (Filter.Eventually.of_forall fun x =>
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (risk_nonneg g (S x))))

namespace Family
variable (Z : Family g (Fin (n+1))) (B : Book (Fin (n+1)))

theorem type_one_input (hg : Estimator g) (i : Fin (n+1)) (h : Z.A i = true) :
    0 ≤ Z.ξ i ∧ Z.ξ i ≤ 0.12 :=
  ⟨(Z.members hg i).1,(Z.members hg i).2.2.1 h⟩

theorem type_two_input (hg : Estimator g) (i : Fin (n+1)) (h : Z.A i = false) :
    0.11 ≤ Z.ξ i ∧ Z.ξ i ≤ 0.34 :=
  ⟨((Z.members hg i).2.2.2.1 h).le,(Z.members hg i).2.1⟩

theorem realize (hg : Estimator g) (hz : StrictMono Z.z) :
    ∃ B : Book (Fin (n+1)), Z.Realizes B := by
  obtain ⟨D,h₁,_,h₂,h₃,h₄⟩ := OrderedList.realize Z.z Z.ξ Z.A Z.kept (Z.type_one_input hg)
    (Z.type_two_input hg) (Z.spacing hz) (Z.spacing_type1 hg hz)
  exact ⟨D,h₁,h₂,h₃,h₄⟩

theorem credit (hg : Estimator g) (h : Z.Realizes B) {t : Grid.Rows}
    (hw : Grid.adjacentCheck t = true) : B.trueCredit t ≤ 0 := by
  have hchain : Chain (Fin (n+1)) Finset.univ B.edges 0 (Fin.last n) :=
    h.1.symm ▸ OrderedList.chain n
  apply chain_credit_nonpos B hchain hw hg
  intro i
  rw [h.2.1,h.2.2.1,h.2.2.2]
  exact (Z.members hg i).2.2.2.2.symm.le

theorem integrated (hg : Estimator g) (hz : StrictMono Z.z) (h : Z.Realizes B)
    {t : Grid.Rows} (hw : Grid.adjacentCheck t = true) :
    (∫ x, B.envelope 0 (Fin.last n) B.trueR x ∂sourceMeasure) + B.trueCredit t ≤ restrictedValue g := by
  apply le_trans (add_le_of_nonpos_right (Z.credit B hg h hw))
  apply integral_mono_ae (B.envelope_continuous 0 (Fin.last n) B.trueR).integrableOn_Icc
    (value_integrable hg)
  filter_upwards [source_support] with x hx
  exact Z.envelope_bound B hz h hg hx

theorem empty_integral (Z₀ : Family g (Fin 0)) (hg : Estimator g) :
    (∫ _ : ℝ, (0.34:ℝ) ∂sourceMeasure) ≤ restrictedValue g := by
  apply integral_mono_ae (integrable_const _) (value_integrable hg)
  filter_upwards [source_support] with x hx
  exact Z₀.empty_bound hg (abs_le.mpr hx)
end Family

theorem continuous_comparison (hg : Estimator g) :
    ((∃ Z : Family g (Fin 0), StrictMono Z.z) ∧
        (∫ _ : ℝ, (0.34:ℝ) ∂sourceMeasure) ≤ restrictedValue g) ∨
    ∃ (n : ℕ) (Z : Family g (Fin (n+1))) (B : Book (Fin (n+1))),
      n+1 ≤ 14 ∧ StrictMono Z.z ∧ Z.Realizes B ∧
      ∀ t : Grid.Rows, Grid.adjacentCheck t = true →
        (∫ x, B.envelope 0 (Fin.last n) B.trueR x ∂sourceMeasure) + B.trueCredit t ≤
          restrictedValue g := by
  obtain ⟨n,Z,hb,hz⟩ := family_bounded hg
  cases n with
  | zero => exact .inl ⟨⟨Z,hz⟩,Z.empty_integral hg⟩
  | succ n =>
    obtain ⟨B,hB⟩ := Z.realize hg hz
    exact .inr ⟨n,Z,B,hb,hz,hB,fun _ ht => Z.integrated B hg hz hB ht⟩

#print axioms sender_bound
#print axioms Family.credit
#print axioms continuous_comparison
end AppendixB
