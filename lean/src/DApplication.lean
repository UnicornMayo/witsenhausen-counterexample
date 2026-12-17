import DVariableSlope
import DBridge

noncomputable section
namespace AppendixD.Variable
open AppendixA Bayes Set MeasureTheory
variable {r : ℝ}

/-- Match the observation integral in eq:slow-loss without changing the Gaussian law. -/
theorem I_eq (hr : 5/4 ≤ r) (T : ℝ) :
    I r T = ∫ z, q r z * max 0 (D r z-T) ∂noise := by
  rw [I,expectation hr,noise_int]

theorem delta_eq (hr : 5/4 ≤ r) {W k : ℝ} (hk : 0 < k) :
    delta r W k =
      (∫ z, q r z * (max 0 (D r z/2-k))^2 ∂noise) +
      sSup ((fun d => (k+d)*I r (T W k d)-r*d^2) '' Icc 0 W) := by
  rw [delta,expectation hr,noise_int]
  unfold tail fees
  congr 2
  exact Set.image_congr fun _ hd => by rw [J_eq hk hd.1]

theorem curvature_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ → ℝ}
    (hs : Measurable S) (s : ℝ) :
    deriv (deriv (risk (fit ν S))) s = curve (fit ν S) s := by
  have h := fit_estimator (ν:=ν) hs
  rw [show deriv (risk (fit ν S)) = AppendixA.slope (fit ν S) from funext fun x => (h.risk_diff x).deriv]
  exact (h.slope_diff s).deriv

theorem segment_slope {S g : ℝ → ℝ} {L U y k l : ℝ} (hs : Response S g)
    (h : Segment S g y L U)
    (hd : Separated S L U (branch g y L) (branch g y U) k l) :
    sSup (rate g y '' Icc L U) < 0.041+0.033*risk g y := by
  obtain ⟨g₀,h₀⟩ := hs.refit L U (h.left.trans h.right)
  exact Variable.slope_sup (h.model hs.analytic) hs.fit h₀ hd
end AppendixD.Variable
