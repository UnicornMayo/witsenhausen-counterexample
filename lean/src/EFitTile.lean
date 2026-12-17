import EFitCorner

/-! A rectangle of valid terminal estimates from four rational inequalities. -/
noncomputable section
namespace AppendixE.Fit.Gauge.Frame
open Real Set Stop
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

theorem tile (c : Frame ℚ) {x y r s : ℚ}
    (hx : (x:ℝ) ∈ Icc 7.30 17) (hy : (y:ℝ) ∈ Icc 7.30 17)
    (hr : (r:ℝ) ∈ Icc 2.16 4.81) (hs : (s:ℝ) ∈ Icc 2.16 4.81)
    (hX : 0 ≤ c.X) (hd : 0 < depth c.z₀ c.r₀)
    (h₀ : c.charge x r ≤ c.M x r) (h₁ : c.charge x s ≤ c.M x s)
    (h₂ : c.charge y r ≤ c.M y r) (h₃ : c.charge y s ≤ c.M y s)
    {z w : ℝ} (hz : z ∈ Icc (x:ℝ) (y:ℝ)) (hw : w ∈ Icc (r:ℝ) (s:ℝ)) :
    legal c.sharp z w := by
  have hp : 0 ≤ c.real.X := by rw [←X_eq];exact_mod_cast hX
  have hh : 0 < h c.real.z₀ c.real.r₀ := by
    change 0 < h c.z₀ c.r₀
    rw [←depth_eq];exact_mod_cast hd
  exact c.real.cert hp hh ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩ ⟨hr.1.trans hw.1,hw.2.trans hs.2⟩
    (c.real.corners hx hy hr hs (c.corner hx hr h₀) (c.corner hx hs h₁)
      (c.corner hy hr h₂) (c.corner hy hs h₃) hz hw)

#print axioms tile
end AppendixE.Fit.Gauge.Frame
