import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

namespace MainPaper.Scalar

open MeasureTheory
open scoped RealInnerProductSpace

/-- Uniform rank law, using the open interval as in the quantile representation. -/
def ranks : Measure ℝ := volume.restrict (Set.Ioo (0:ℝ) 1)

instance : IsFiniteMeasure ranks := by
  constructor
  simp [ranks, Measure.restrict_apply, Real.volume_Ioo]

abbrev H (n : ℕ) := PiLp 2 (fun _ : Fin n => Lp ℝ 2 ranks)

variable {n : ℕ} {m : Fin n → ℝ} {f g : Fin n → ℝ → ℝ}

/-- Placing the masses in the coordinates also allows zero masses. -/
def embed (m : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 ranks) : H n :=
  WithLp.toLp 2 (fun i => Real.sqrt (m i) • (hf i).toLp (f i))

private theorem inner_toLp {r s : ℝ → ℝ} (hr : MemLp r 2 ranks)
    (hs : MemLp s 2 ranks) :
    ⟪hr.toLp r, hs.toLp s⟫ = ∫ u, r u * s u ∂ranks := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr.coeFn_toLp, hs.coeFn_toLp] with u hu hv
  rw [hu, hv, Real.inner_apply, mul_comm]

theorem embed_inner (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, MemLp (f i) 2 ranks)
    (hg : ∀ i, MemLp (g i) 2 ranks) :
    ⟪embed m f hf, embed m g hg⟫ =
      ∑ i, m i * ∫ u in Set.Ioo (0:ℝ) 1, f i u * g i u := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪Real.sqrt (m i) • (hf i).toLp (f i),
    Real.sqrt (m i) • (hg i).toLp (g i)⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, Real.sq_sqrt (hm i),
    inner_toLp]
  rfl

theorem embed_norm_sq (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, MemLp (f i) 2 ranks) :
    ‖embed m f hf‖ ^ 2 = ∑ i, m i * ∫ u in Set.Ioo (0:ℝ) 1, (f i u) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, embed_inner hm hf hf]
  simp only [sq]

theorem embed_sub (m : Fin n → ℝ) (hf : ∀ i, MemLp (f i) 2 ranks)
    (hg : ∀ i, MemLp (g i) 2 ranks) :
    embed m (fun i => f i - g i) (fun i => (hf i).sub (hg i)) =
      embed m f hf - embed m g hg := by
  apply PiLp.ext
  intro i
  change Real.sqrt (m i) • ((hf i).sub (hg i)).toLp (f i - g i) = _
  rw [MemLp.toLp_sub, smul_sub]
  rfl

/-- For a direction of mean zero in every group, removing any groupwise constants
from the other factor leaves the linear term unchanged. -/
theorem embed_inner_center (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, MemLp (f i) 2 ranks)
    (hg : ∀ i, MemLp (g i) 2 ranks)
    (hz : ∀ i, (∫ u in Set.Ioo (0:ℝ) 1, g i u) = 0) (c : Fin n → ℝ) :
    ⟪embed m (fun i => f i - fun _ => c i)
        (fun i => (hf i).sub (memLp_const (c i))), embed m g hg⟫ =
      ⟪embed m f hf, embed m g hg⟫ := by
  have hc : ∀ i, MemLp (fun _ : ℝ => c i) 2 ranks := fun i => memLp_const (c i)
  rw [embed_sub m hf hc, inner_sub_left, embed_inner hm hc hg]
  simp only [integral_const_mul, hz, mul_zero, Finset.sum_const_zero, sub_zero]

#print axioms embed_inner
#print axioms embed_norm_sq
#print axioms embed_sub
#print axioms embed_inner_center

end MainPaper.Scalar
