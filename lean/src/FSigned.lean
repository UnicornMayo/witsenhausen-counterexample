import FDensity
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! Signed perturbations are actual signed measures. Integration uses their
Jordan parts. The Gaussian convolution test characterizes scalar multiples. -/
noncomputable section
namespace AppendixF.Mix
open MeasureTheory AppendixA AppendixD.Bayes Set
set_option maxHeartbeats 2000000

def signedP (σ : SignedMeasure ℝ) (y : ℝ) :=
  p σ.toJordanDecomposition.posPart y - p σ.toJordanDecomposition.negPart y

def signedU (μ : Measure ℝ) (σ : SignedMeasure ℝ) (y : ℝ) :=
  (∫ s, (s-g μ y)*phi (y-s) ∂σ.toJordanDecomposition.posPart) -
   ∫ s, (s-g μ y)*phi (y-s) ∂σ.toJordanDecomposition.negPart

def relative (μ : Measure ℝ) (σ : SignedMeasure ℝ) (y : ℝ) := signedP σ y / p μ y

variable {μ ν α β : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [IsFiniteMeasure α] [IsFiniteMeasure β]

theorem p_add (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β] (y : ℝ) :
    p (α+β) y = p α y + p β y :=
  integral_add_measure (lk_int measurable_id y) (lk_int measurable_id y)

theorem multiple_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (∀ y, p α y - p β y = c*p μ y) ↔
      α.toSignedMeasure - β.toSignedMeasure = c • μ.toSignedMeasure := by
  let r : NNReal := ⟨c,hc⟩
  have hh : (r • μ).toSignedMeasure = c • μ.toSignedMeasure := by
    rw [Measure.toSignedMeasure_smul]
    rfl
  have hp (y : ℝ) : p (r • μ + β) y = c*p μ y + p β y := by
    rw [p_add]
    unfold p den
    rw [integral_smul_nnreal_measure]
    rfl
  rw [sub_eq_iff_eq_add,← hh,← Measure.toSignedMeasure_add,Measure.toSignedMeasure_eq_toSignedMeasure_iff]
  constructor
  · intro he
    exact injective (funext fun y => ((sub_eq_iff_eq_add.mp (he y)).trans (hp y).symm))
  intro he y
  rw [sub_eq_iff_eq_add,← hp,he]

theorem multiple (c : ℝ) :
    (∀ y, p α y - p β y = c*p μ y) ↔
      α.toSignedMeasure - β.toSignedMeasure = c • μ.toSignedMeasure := by
  rcases le_total 0 c with hc|hc
  · exact multiple_nonneg hc
  have he := multiple_nonneg (α:=β) (β:=α) (μ:=μ) (neg_nonneg.mpr hc)
  have e : (-c) • μ.toSignedMeasure = -(c • μ.toSignedMeasure) := by
    ext1 t ht
    rw [_root_.smul_apply,_root_.neg_apply,_root_.smul_apply,
      smul_eq_mul,smul_eq_mul,neg_mul]
  rw [e] at he
  constructor
  · intro h
    have hh := he.mp (fun y => by linarith only [h y])
    simpa only [neg_sub,neg_neg] using congrArg Neg.neg hh
  intro h y
  have hh := he.mpr (by rw [← h,neg_sub]) y
  linarith only [hh]

theorem signedP_multiple (σ : SignedMeasure ℝ) (c : ℝ) :
    (∀ y, signedP σ y = c*p μ y) ↔ σ = c • μ.toSignedMeasure := by
  unfold signedP
  rw [multiple]
  exact iff_of_eq (congrArg (fun τ => τ = c • μ.toSignedMeasure)
    (SignedMeasure.toSignedMeasure_toJordanDecomposition σ))

theorem signedP_difference (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β] (y : ℝ) :
    signedP (α.toSignedMeasure - β.toSignedMeasure) y = p α y - p β y := by
  let σ := α.toSignedMeasure - β.toSignedMeasure
  have he : (σ.toJordanDecomposition.posPart + β).toSignedMeasure =
      (σ.toJordanDecomposition.negPart + α).toSignedMeasure := by
    have h := SignedMeasure.toSignedMeasure_toJordanDecomposition σ
    unfold JordanDecomposition.toSignedMeasure at h
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add,sub_eq_iff_eq_add.mp h]
    unfold σ
    abel
  have h := congrArg (fun ρ => p ρ y) (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp he)
  rw [p_add,p_add] at h
  change p σ.toJordanDecomposition.posPart y - p σ.toJordanDecomposition.negPart y = _
  linarith only [h]

end AppendixF.Mix
