import EFitRectangle

/-! Pull the normalized ratio bound back to the original state law. -/
noncomputable section
namespace AppendixE.Fit.Gauge.Frame
open Real Set Stop AppendixD
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800

variable (c : Frame ℝ)

theorem padded {z r : ℝ} (hp : 0 < h c.z₀ c.r₀) (hh : 0 < h z r) :
    h z r^2 * needed earlyL (c.j z r) ≤
      h c.z₀ c.r₀^2 * (exp (c.θ z r)*exp (c.A z r)) := by
  let τ := h z r/h c.z₀ c.r₀-1
  have h₁ : h z r ≤ h c.z₀ c.r₀*exp τ := by
    rw [mul_comm,←div_le_iff₀ hp]
    exact (show h z r/h c.z₀ c.r₀ = τ+1 by unfold τ;ring).le.trans (add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le h₁ 2)
    (show 0 ≤ needed earlyL (c.j z r) by exact (exp_pos _).le)).trans
  rw [mul_pow,mul_assoc,needed,sq (exp τ),←exp_add,←exp_add,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp];unfold τ θ level
  linarith only [sq_nonneg (z-c.z₀)]

def legal (sharp : Bool) (z r : ℝ) :=
  earlyA z (z+r)*needed earlyL (if sharp then earlyH z r else 6) ≤
    mass (z-(if sharp then 3.18 else 2.30)) (z+r)

theorem cert {z r : ℝ} (hx : 0 ≤ c.X) (hp : 0 < h c.z₀ c.r₀)
    (hz : z ∈ Icc 7.30 17) (hr : r ∈ Icc 2.16 4.81) (ht : c.test z r ≤ 0) :
    legal c.sharp z r := by
  have hw : 0 < r+c.b := by linarith only [hr.1,c.b_pos]
  have he : (if c.sharp then (3.18:ℝ) else 2.30)=c.b := by unfold b;split <;> norm_num
  rw [legal,he,mass_eq hw,a_eq hz hr,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Force.gamma_pos _).le
  have h₀ := c.padded hp (h_pos hz hr)
  have h₁ := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ (4/19)*V (u z r) (v z r) by have := V_pos (u z r) (v z r); positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (c.support z r hx) hw.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_nonpos.mp ht) (exp_pos (c.A z r)).le) hw.le)
  refine (le_trans (le_of_eq (by unfold j;ring)) h₁).trans_eq ?_
  field_simp

#print axioms cert
end AppendixE.Fit.Gauge.Frame
