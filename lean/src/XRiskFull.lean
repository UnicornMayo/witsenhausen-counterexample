import ALocateOde
import ADeriv

/-! Appendix A, full risk. A stationary point and a differential inequality
give the cosine lower envelope on both sides of the site. -/
noncomputable section
namespace WitsExt.Site
open Real AppendixA
set_option maxHeartbeats 1300000

def fullW (a α ω t ξ : ℝ) := ξ + a*t^2 + (α-ξ)*(1-cos (ω*t))

/-- The Wronskian argument applies to any positive frequency.
The estimator and the two parameter choices play no role here. -/
theorem full_price {e d dd : ℝ → ℝ} {z u ω α T : ℝ}
    (he : ∀ y, HasDerivAt e (d y) y) (hd : ∀ y, HasDerivAt d (dd y) y)
    (hz : d z = 0) (hw : 0 < ω)
    (hc : ∀ y, 0 ≤ dd y + ω^2*(e y-α))
    (hT : T ≤ π/ω) (hu : |u| ≤ T) (a : ℝ) :
    fullW a α ω |u| (e z) ≤ e (z+u) - u*d z + a*u^2 := by
  have hb (y : ℝ) : ω^2*α - ω^2*e y ≤ dd y := by linarith only [hc y]
  obtain ⟨E,D,G,hE,hD,hz',h0,h1,_,hC⟩ :=
    Locate.oriented he hd hz hb (z+u)
  rw [add_sub_cancel_left] at h1
  have hi (y : ℝ) : ω^2*(α-E y) ≤ G y := by rw [mul_sub]; exact hC y
  have h := Locate.forward hE hD hz' hi hw (abs_nonneg u)
    (by rw [mul_comm]; exact (le_div_iff₀ hw).mp (hu.trans hT))
  rw [h0,h1] at h
  rw [fullW,sq_abs,hz]
  linarith only [h]

theorem full_risk {g : ℝ → ℝ} (hg : Estimator g) {z u ω α T : ℝ}
    (hz : AppendixA.slope g z = 0) (hw : 0 < ω)
    (hc : ∀ y, 0 ≤ curve g y + ω^2*(risk g y-α))
    (hT : T ≤ π/ω) (hu : |u| ≤ T) (a : ℝ) :
    fullW a α ω |u| (risk g z) ≤ risk g (z+u) - u*deriv (risk g) z + a*u^2 := by
  rw [(hg.risk_diff z).deriv]
  exact full_price hg.risk_diff hg.slope_diff hz hw hc hT hu a

#print axioms full_price
#print axioms full_risk
end WitsExt.Site
