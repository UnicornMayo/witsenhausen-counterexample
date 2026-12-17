import EFitAtScale
import EFitExpRat

/-! Every corner of a rectangle can be checked with rational arithmetic.
The ratio test itself stays in ℝ, with explicit conversions below. -/
noncomputable section
namespace AppendixE.Fit.Gauge.Frame
open Real Set Stop
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000

def H (z r : ℚ) := 5145/1000+52/1000*z+(277/1000+8/10000*z)*r
def depth (z r : ℚ) := H z r-3/100-r
def tilt (c : Frame ℚ) (z r : ℚ) :=
  let y := if c.sharp then H z r else 6
  3760/1000+3215/1000*(y-655/100)+55/100*(y-655/100)^2+107/20000-c.A z r+
    2*(depth z r / depth c.z₀ c.r₀-1)+24/10000*(z-c.z₀)^2
def charge (c : Frame ℚ) (z r : ℚ) :=
  (4/19)*depth c.z₀ c.r₀^2 * (GT.up (c.tilt z r)/(r+c.b) *
    high ((z+r)*depth z r/25) (depth z r^2/50))

def real (c : Frame ℚ) : Frame ℝ := ⟨c.z₀,c.r₀,c.p,c.q,c.sharp⟩

theorem H_eq (z r : ℚ) : (H z r : ℝ)=earlyH z r := by
  unfold H earlyH;push_cast;ring
theorem depth_eq (z r : ℚ) : (depth z r : ℝ)=h z r := by
  unfold depth h;push_cast;rw [H_eq];ring
theorem b_eq (c : Frame ℚ) : (c.b : ℝ)=c.real.b := by
  unfold real b;simp only;split <;> push_cast <;> rfl
theorem X_eq (c : Frame ℚ) : (c.X : ℝ)=c.real.X := by
  unfold X w;push_cast;rw [b_eq];rfl
theorem A_eq (c : Frame ℚ) (z r : ℚ) : (c.A z r : ℝ)=c.real.A z r := by
  unfold A u₁ u₂ w;push_cast;rw [b_eq];rfl
theorem tilt_eq (c : Frame ℚ) (z r : ℚ) : (c.tilt z r : ℝ)=c.real.θ z r := by
  unfold tilt θ level j earlyL;dsimp only
  push_cast
  rw [A_eq,depth_eq,depth_eq]
  change _ = 3.760+3.215*((if c.sharp then earlyH z r else 6)-6.55)+
    0.55*((if c.sharp then earlyH z r else 6)-6.55)^2+
    0.0107/2-c.real.A z r+2*(h z r/h c.z₀ c.r₀-1)+0.0024*((z:ℝ)-c.z₀)^2
  split <;> push_cast <;> try rw [H_eq]
  all_goals ring
theorem moment_eq (n i : ℕ) (x : ℚ) :
    (↑(moment n i x : ℚ) : ℝ)=moment n i (x:ℝ) := by unfold moment; push_cast; rfl
theorem row_eq (j : ℕ) (x a b c d e f : ℚ) :
    (↑(row j x a b c d e f : ℚ) : ℝ)=row j (x:ℝ) a b c d e f := by
  unfold row;push_cast;simp only [moment_eq]
theorem low_eq (j : ℕ) (x b : ℚ) :
    (↑(low j x b : ℚ) : ℝ)=low j (x:ℝ) b := by
  unfold low;rw [row_eq];push_cast;rfl
theorem high_eq (x b : ℚ) : (↑(high x b : ℚ) : ℝ)=high (x:ℝ) b := by
  unfold high;rw [row_eq];push_cast;rfl
theorem M_eq (c : Frame ℚ) (z r : ℚ) : (c.M z r : ℝ)=c.real.M z r := by
  unfold M;push_cast;simp only [A_eq,low_eq,X_eq]
  unfold B u₁ u₂ w;push_cast;rw [b_eq];rfl

theorem corner (c : Frame ℚ) {z r : ℚ} (hz : (z:ℝ) ∈ Icc 7.30 17) (hr : (r:ℝ) ∈ Icc 2.16 4.81)
    (hc : c.charge z r ≤ c.M z r) : c.real.test z r ≤ 0 := by
  apply sub_nonpos.mpr
  rw [←M_eq]
  apply le_trans _ (show (c.charge z r : ℝ) ≤ (c.M z r : ℝ) by exact_mod_cast hc)
  unfold charge;push_cast
  rw [high_eq,b_eq,depth_eq]
  push_cast
  simp only [depth_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : 0 < (r:ℝ)+c.real.b := by linarith only [c.real.b_pos,hr.1]
  have h₁ := GT.up_bound (c.tilt z r)
  rw [tilt_eq] at h₁
  have hu : 0 ≤ u z r := div_nonneg
    (mul_nonneg (by linarith only [hz.1,hr.1]) (h_pos hz hr).le) (by norm_num)
  have hv : 0 ≤ v z r := by unfold v;positivity
  exact mul_le_mul (div_le_div_of_nonneg_right h₁ hp.le) (V_eval hu hv)
    (V_pos _ _).le (div_nonneg ((exp_pos _).le.trans h₁) hp.le)

#print axioms corner
end AppendixE.Fit.Gauge.Frame
