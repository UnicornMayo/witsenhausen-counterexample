import EEndChi
import EEndMiddle

/-! Explicit cap on each of the three binary costs, and bounds for
the coefficients needed on the outgoing and incoming strips. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set AppendixA
set_option maxHeartbeats 2400000
variable {z : ℝ}

def gap (z : ℝ) := N z-z
def tilt (z : ℝ) := -L z/gap z
def pivot (z : ℝ) := gap z/2-tilt z
def weight (z : ℝ) := phi 0*exp (-(pivot z)^2/2)
def cap (z : ℝ) := weight z*Heat.Chi.cap (gap z/2) ((1-tilt z^2)/2)
def binary (z : ℝ) := M z*gap z*cap z
def slope2 (z : ℝ) := 0.126*(gap z)^3*cap z/2
def slope3 (z : ℝ) := 0.076*(gap z)^4*cap z/6
def atom (z : ℝ) := gap z*cap z/2
def lower (z : ℝ) := weight (-z)*(π-4/(gap (-z)/2)^2)*(gap (-z)/2)
def upper (z : ℝ) := 1.254*exp (-(pivot (-z))^2/2)*(gap (-z)-pivot (-z))

theorem gap_pos (z : ℝ) : 0 < gap z := by unfold gap;linarith [Log.low z]

theorem tilt_eq (z : ℝ) : 2*(gap z/2)*(-tilt z)=L z := by
  have hp := gap_pos z
  unfold tilt
  field_simp

theorem overlap (hs : (tilt z)^2 ≤ 1) :
    gap z*(∫ x, Heat.w (gap z) (L z) x) ≤ cap z := by
  have he := Heat.Chi.corrected (by linarith [gap_pos z]) (tilt_eq z) hs
  rw [show 2*(gap z/2)=gap z by ring] at he
  exact he

theorem binary_le (hs : (tilt z)^2 ≤ 1) : B z ≤ binary z := by
  rw [Overlap.identity,binary]
  have hp := mul_nonneg (m_pos z).le (gap_pos z).le
  have he := mul_le_mul_of_nonneg_left (overlap hs) hp
  unfold gap at *
  linarith only [he]

theorem outgoing (hl : 7.30 ≤ z) (hu : z < 17) (hs : (tilt z)^2 ≤ 1) :
    A z ≤ atom z ∧ alpha z ≤ slope2 z ∧ beta z ≤ slope3 z := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];linarith
  have hh := mul_le_mul_of_nonneg_left (overlap hs) (pow_nonneg (gap_pos z).le 4)
  exact Heat.Out.charges (by unfold gap;linarith [Log.low z]) le_rfl
    (all_gaps hz) (log_pos hl) hh

theorem incoming_lower {a L s : ℝ} (ha : 0 < a) (hr : 2*a*(-s)=L) (hs : 0 ≤ s)
    (hs' : s ≤ 1) :
    phi 0*exp (-(a-s)^2/2)*(π-4/a^2)*a ≤ 2*a*(∫ y, (2*a-y)*Heat.w (2*a) L y) := by
  have hi : Integrable (fun y => (2*a-y)*Heat.w (2*a) L y) volume := by
    convert Heat.int_poly (2*a) L (2*a) (-1) 0 0 0 using 1
    funext y;unfold Free.quartic;ring
  have hh (t : ℝ) (ht : 0 ≤ t) :
      Heat.Upper.cond s t (fun _ => -1) ≤ 2*(-1)+2*(1/2)*t^2 := by
    have hh := (Heat.Upper.paired hs hs' ht).2.2.1
    unfold Heat.Upper.cond Heat.Upper.total at *
    linarith only [hh]
  have h₁ := Heat.Upper.integrated ha hr rfl (p:=fun _ => -1)
    (by simp_rw [neg_one_mul];exact (Overlap.int_w _ _).neg) (by norm_num) hh
  simp_rw [neg_one_mul,integral_neg] at h₁
  have h₂ : 0 ≤ -L := by linarith [mul_nonneg ha.le hs]
  have hj : Integrable (fun y => -y*Heat.w (2*a) (-L) y) volume := by
    convert Heat.int_poly (2*a) (-L) 0 (-1) 0 0 0 using 1
    funext y;unfold Free.quartic;ring
  have ht := Heat.Out.estimate (show 0 < 2*a by positivity) h₂ hj
    (p:=fun y => -y) (m:=-a) (fun x hx => ⟨by linarith,by linarith⟩)
  rw [←Heat.Out.mirror_int (fun x => -x*Heat.w (2*a) (-L) x) (2*a),
    ←Heat.Out.mirror_int (Heat.w (2*a) (-L)) (2*a)] at ht
  simp_rw [Overlap.symmetry (show 0 < 2*a by positivity),neg_mul,
    mul_left_comm _ (exp L) _,integral_neg,integral_const_mul] at ht
  have h₃ : a*(∫ y, Heat.w (2*a) L y) ≤ ∫ y, (2*a-y)*Heat.w (2*a) L y := by
    apply le_of_mul_le_mul_left _ (exp_pos L)
    linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₃ ha.le]

theorem incoming (hs : 0 ≤ tilt (-z)) (hu : tilt (-z) ≤ 1) :
    lower z ≤ A (-z) ∧ A (-z) ≤ upper z := by
  have hp : 0 < gap (-z)/2 := half_pos (gap_pos _)
  have h₁ := incoming_lower hp (tilt_eq (-z)) hs hu
  have h₂ := Heat.Upper.atomic hp hs hu (tilt_eq (-z)) rfl
  rw [show 2*(gap (-z)/2)=gap (-z) by ring] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms incoming
#print axioms outgoing
end AppendixE.End.Ref.Mid
