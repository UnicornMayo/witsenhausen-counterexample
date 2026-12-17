import EFitPolyGauge
import EFitLateGauge

/-! Normalize the two state integrals to [0,1] at their shared switch.
All Gaussian factors at the switch then cancel. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real MeasureTheory Set AppendixD Stop
set_option maxHeartbeats 2400000

def h (z r : ℝ) := earlyH z r-0.03-r
def u (z r : ℝ) := (z+r)*h z r/25
def v (z r : ℝ) := (h z r)^2/50
def C (q w : ℝ) := unit (fun t => exp (q*w*t/25-w^2*t^2/50))

theorem h_pos {z r : ℝ} (hz : z ∈ Icc 7.30 17) (hr : r ∈ Icc 2.16 4.81) :
    0 < h z r := by
  unfold h
  linarith only [(early_range hz hr).1,hr.2]

theorem scale (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..a, f t) = a*unit (fun t => f (a*t)) := by
  unfold unit
  change _ = a * ∫ t in (0:ℝ)..1, f (a*t)
  rw [intervalIntegral.integral_comp_mul_left f ha.ne',mul_zero,mul_one,smul_eq_mul,
    mul_inv_cancel_left₀ ha.ne']

theorem mass_eq {z r b : ℝ} (hw : 0 < r+b) :
    mass (z-b) (z+r) = γ (z+r)*((r+b)*C (z+r) (r+b)) := by
  have hx := Odds.backward (z+r) (r+b)
  rw [show z+r-(r+b)=z-b by ring,Odds.integral,scale _ hw] at hx
  rw [mass,mul_comm (γ _),←div_eq_iff (Force.gamma_pos (z+r)).ne',←hx]
  unfold Odds.E C;congr 2;ext t;congr 1;ring

theorem weighted_integral (q : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ici q, 0.08*max (a-(x-q)) 0 * γ x) =
      γ q * (0.08*a^2*V (q*a/25) (a^2/50)) := by
  let f := fun x => 0.08*max (a-(x-q)) 0 * γ x
  have he : (∫ x in Ioc q (q+a), f x) = ∫ x in Ioi q, f x := by
    have hh := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ:=volume.restrict (Ioi q)) (s:=Iic (q+a)) (f:=f) (by
        intro x hx
        simp only [mem_Iic,not_le] at hx
        simp [f,max_eq_right (show a-(x-q) ≤ 0 by linarith)])
    rwa [Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic] at hh
  change (∫ x in Ici q, f x) = _
  rw [integral_Ici_eq_integral_Ioi,←he,←intervalIntegral.integral_of_le (by linarith : q ≤ q+a),
    show (∫ x in q..q+a, f x) = (∫ t in (0:ℝ)..a, f (q+t)) by
      rw [intervalIntegral.integral_comp_add_left,add_zero],scale _ ha]
  rw [V,unit,unit,←mul_assoc,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  unfold f;dsimp only
  rw [gamma_ratio q (q+a*t),max_eq_left
    (show 0 ≤ a-(q+a*t-q) by linarith only [mul_le_mul_of_nonneg_left ht.2 ha.le]),
    show (q^2-(q+a*t)^2)/50= -(q*a/25*t)-a^2/50*t^2 by ring]
  ring

theorem a_eq {z r : ℝ} (hz : z ∈ Icc 7.30 17) (hr : r ∈ Icc 2.16 4.81) :
    earlyA z (z+r)=γ (z+r)*((4/19)*h z r^2*V (u z r) (v z r)) := by
  rw [earlyA,show z+r-z=r by ring,Force.gamma_int measurableSet_Ici]
  have he (x : ℝ) : earlyH z r-0.03-(x-z)=h z r-(x-(z+r)) := by unfold h;ring
  simp_rw [Stop.weight,he]
  rw [weighted_integral _ (h_pos hz hr)]
  unfold u v; ring

#print axioms mass_eq
#print axioms a_eq
end AppendixE.Fit.Gauge
