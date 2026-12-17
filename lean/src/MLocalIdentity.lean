import MLocalBase
import MLocalReflect

noncomputable section
namespace MainPaper.Local
open MeasureTheory
set_option maxHeartbeats 1500000
variable {G : Measure ℝ} [NullSingletonClass G] (hs : G.map (fun x => -x) = G)
    {c : Scheme} (hv : c.Valid)
include hs hv

theorem ref_left (z p : ℝ) :
    (∫ x in c.r (-z)..(-p), c.F (-z) x ∂G) =
      ∫ x in p..c.ℓ z, c.F z x ∂G := by
  have h := reflect hs (c.F (-z)) p (c.ℓ z)
  rw [show -c.ℓ z = c.r (-z) by simp [Scheme.ℓ]] at h
  simpa only [hv.even] using h

theorem local_identity {u : Group} (hf : FiniteTerms G c u) :
    localCost G c u - (left G c u + right G c u) =
    reference G c u.z - c.v (-u.z) - c.v u.z := by
  have hF := (hf.first.trans hf.mid).trans hf.last
  have hL := (reflect_int hs u.L u.p u.q).mp hf.left
  unfold localCost left right T reference
  rw [intervalIntegral.integral_add (hF.add hf.right) hL,
    intervalIntegral.integral_add hF hf.right,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.first.trans hf.mid) hf.last,
    ← intervalIntegral.integral_add_adjacent_intervals hf.first hf.mid,
    ref_left hs hv,reflect hs u.L,hv.transfer]
  ring

theorem local_lower {u : Group} (hf : FiniteTerms G c u) {η : ℝ}
    (hη : c.v (-u.z) + c.v u.z - η ≤ reference G c u.z) :
    left G c u + right G c u - η ≤ localCost G c u := by
  linarith only [local_identity hs hv hf,hη]
#print axioms local_identity
end MainPaper.Local
