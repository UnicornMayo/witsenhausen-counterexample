import SourceActual
import SourceMeasure
import SourceNumbers
import Receipts
import TiltActual

/-! The actual Gaussian source, integer weights and the binary/mark ledger.
The finite inputs for these specializations are recorded in Grid.Receipts. -/

noncomputable section
namespace AppendixC.Source
open MeasureTheory Grid

def nodeMass (t : Rows) (i : Node) : ℤ := mu t i.val

lemma nodeMass_total (t : Rows) : ∑ i, nodeMass t i = hatTotal t := by
  unfold nodeMass hatTotal
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_bij (fun i _ => (i.val+1600).toNat)
  · intro i _
    have := Finset.mem_Icc.mp i.property
    rw [Finset.mem_range]
    omega
  · intro i _ j _ h
    have hi := Finset.mem_Icc.mp i.property
    have hj := Finset.mem_Icc.mp j.property
    apply Subtype.ext
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨⟨(j:ℤ)-1600, Finset.mem_Icc.mpr (by omega)⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i _
    have hi := Finset.mem_Icc.mp i.property
    congr 1
    omega

theorem actual_hatTotal [Grid.Receipts] : hatTotal inputs = 1999871702 :=
  (nodeMass_total inputs).symm.trans Split.actual_nodes

theorem accurate_hat {t : Rows} (h : SourceBox.Accurate t) (i : Node) :
    (nodeMass t i:ℝ) / S ≤ ∫ x, tent i x ∂sourceMeasure := by
  apply source_hat_floor
  have hm := Finset.mem_Icc.mp i.property
  have hv := (h.1 i.val.natAbs (by omega)).2
  unfold nodeMass Grid.mu
  rw [← hv]
  unfold Tilt.scale
  congr 1
  ring

theorem accurate_weight {t : Rows} (h : SourceBox.Accurate t) (i : Pos) (n : Mark) :
    Grid.weight t i.val n.val =
      Tilt.vertexWeight (decide (n.val < 25)) (Grid.mark n.val) (center i.val) := by
  have hi : (center i.val).natAbs ≤ 480 := by unfold center; omega
  have hv := (h.2 n.val n.isLt _ hi).2
  unfold Grid.weight Tilt.vertexWeight Tilt.weight
  rw [← hv]
  have hmag : ((center i.val).natAbs:ℝ)/100 = |(center i.val:ℝ)/100| := by
    rw [abs_div, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by norm_num : (0:ℝ)<100)]
  rw [hmag, Tilt.mass_abs]
  unfold Tilt.scale
  congr 1
  ring

theorem actual_weight [Grid.Receipts] (i : Pos) (n : Mark) :
    Grid.weight inputs i.val n.val =
      Tilt.vertexWeight (decide (n.val < 25)) (Grid.mark n.val) (center i.val) :=
  accurate_weight SourceBox.actual_source i n

namespace Book
variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I)

/-- The source side now uses the true restricted N(0,25) and all rounded hat
masses. The geometric support hypothesis and pointwise node floor remain. -/
theorem source_transfer {t : Rows} (ht : SourceBox.Accurate t)
    (hs : ValidSamples t) (hw : adjacentCheck t = true) (hT : hatTotal t = 1999871702)
    (y : ℝ → ℝ) (node : B.Outcome → Node → ℤ)
    (hy : Integrable y sourceMeasure)
    (hpoint : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ (draw : B.Outcome → ℝ) (q : Law Node),
      Support B.law (1/20) (y x) draw ∧ q.w = (fun i => tent i x) ∧
      ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S))
    (hfloor : ∀ o i, -20000000 ≤ node o i) :
    B.law.avg (fun o => net ((∑ i, nodeMass t i * node o i) + B.extra t o)) ≤
      (∫ x, y x ∂sourceMeasure) + B.trueCredit t :=
  expected_net sourceMeasure B.law tent y node (nodeMass t) (B.extra t) (B.trueCredit t)
    source_mass source_integrable hy (source_support.mono hpoint) (accurate_hat ht)
    ((nodeMass_total t).trans hT) hfloor (B.ledger t hs hw)

theorem actual_transfer [Grid.Receipts] (y : ℝ → ℝ) (node : B.Outcome → Node → ℤ)
    (hy : Integrable y sourceMeasure)
    (hpoint : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ (draw : B.Outcome → ℝ) (q : Law Node),
      Support B.law (1/20) (y x) draw ∧ q.w = (fun i => tent i x) ∧
      ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S))
    (hfloor : ∀ o i, -20000000 ≤ node o i) :
    B.law.avg (fun o => net ((∑ i, nodeMass inputs i * node o i) + B.extra inputs o)) ≤
      (∫ x, y x ∂sourceMeasure) + B.trueCredit inputs :=
  B.source_transfer SourceBox.actual_source samples_ok Grid.weights_ok actual_hatTotal
    y node hy hpoint hfloor

end Book
end AppendixC.Source
