import EFitTriangle

/-! The pair is translated to 0,d. Both displacements have inward sign.
The two likelihood integrals below give the true observation law after
spreading the atoms, and its conditional action mean. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Real AppendixA
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

namespace Law
variable (M : Law)

theorem cont_amp : Continuous M.amp :=
  continuous_iff_continuousAt.mpr fun x => (M.diff_amp x).continuousAt
theorem cont_vel : Continuous M.vel :=
  continuous_iff_continuousAt.mpr fun x => (M.diff_vel x).continuousAt

theorem den (x : ℝ) : (∫ z, phi (x-z) ∂M.μ) = phi x*M.amp x := by
  simp_rw [shifted]
  exact integral_const_mul _ _

theorem num (x : ℝ) : (∫ z, z*phi (x-z) ∂M.μ) = phi x*M.vel x := by
  simp_rw [shifted,mul_left_comm _ (phi x)]
  exact integral_const_mul _ _

end Law

namespace Pair
variable (P : Pair) (M N : Law)
def mass (x : ℝ) :=
  P.m*(∫ z, phi (x-z) ∂M.μ) + P.n*(∫ z, phi (x-(P.d-z)) ∂N.μ)
def raw (x : ℝ) :=
  P.m*(∫ z, z*phi (x-z) ∂M.μ) + P.n*(∫ z, (P.d-z)*phi (x-(P.d-z)) ∂N.μ)
def fit (x : ℝ) := P.raw M N x/P.mass M N x
def atom (x : ℝ) := P.d*P.r x
def gain (x : ℝ) := P.mass M N x*(P.fit M N x-P.atom x)^2
def change (x : ℝ) := P.main M N x + P.tail M N x

theorem rev_phi (x z : ℝ) : phi (x-(P.d-z)) = phi (P.d-x-z) := by
  unfold phi
  rw [show (x-(P.d-z))^2=(P.d-x-z)^2 by ring]

theorem mass_id (x : ℝ) :
    P.mass M N x = P.m*(phi x*M.amp x) + P.n*(phi (P.d-x)*N.amp (P.d-x)) := by
  unfold mass
  simp_rw [P.rev_phi,M.den,N.den]

theorem raw_id (x : ℝ) :
    P.raw M N x = P.m*(phi x*M.vel x) +
      P.n*(P.d*(phi (P.d-x)*N.amp (P.d-x))-phi (P.d-x)*N.vel (P.d-x)) := by
  unfold raw
  simp_rw [P.rev_phi,sub_mul P.d _ (phi _)]
  rw [integral_sub (N.int (by unfold phi;fun_prop)) (N.int (by unfold phi;fun_prop)),
    integral_const_mul,N.den,M.num,N.num]

theorem mass_low (x : ℝ) : 0.9945*P.p x ≤ P.mass M N x := by
  rw [P.mass_id,p]
  linarith only [mul_le_mul_of_nonneg_left (M.lower x) (mul_pos P.pm (phi_pos x)).le,
    mul_le_mul_of_nonneg_left (N.lower (P.d-x)) (mul_pos P.pn (phi_pos (P.d-x))).le]

theorem mass_pos (x : ℝ) : 0 < P.mass M N x :=
  lt_of_lt_of_le (mul_pos (by norm_num) (P.pos _)) (P.mass_low M N _)

theorem change_id (x : ℝ) :
    P.p x * P.change M N x = P.raw M N x - P.atom x * P.mass M N x := by
  rw [P.raw_id,P.mass_id,mul_sub P.n,←mul_assoc P.n P.d,
     show P.n*P.d*(phi (P.d-x)*N.amp (P.d-x))-P.n*(phi (P.d-x)*N.vel (P.d-x)) =
       P.n*phi (P.d-x)*(P.d*N.amp (P.d-x)-N.vel (P.d-x)) by ring]
  simp only [←mul_assoc P.m (phi x),←mul_assoc P.n (phi (P.d-x)),←P.ps,←P.pr]
  unfold change atom main poly tail left right
  rw [M.amp_split,N.amp_split,M.vel_split,N.vel_split,s]
  ring

theorem gain_step (x : ℝ) :
    0.9945*P.gain M N x ≤ P.p x*(P.change M N x)^2 := by
  have h := P.change_id M N x
  have ha := P.mass_pos M N x
  have hb := P.pos x
  have he : P.p x * P.change M N x = P.mass M N x * (P.fit M N x-P.atom x) := by
    rw [h,fit,mul_sub,mul_div_cancel₀ _ ha.ne',mul_comm (P.atom x)]
  unfold gain
  rw [←mul_le_mul_iff_right₀ hb,←mul_assoc (P.p x) (P.p x),←sq,←mul_pow,he,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (P.mass_low M N x)
    (mul_nonneg ha.le (sq_nonneg (P.fit M N x-P.atom x)))]

theorem gain_cont : Continuous (P.gain M N) := by
  have hm : Continuous (P.mass M N) := by
    rw [funext (P.mass_id M N)]
    have ha := M.cont_amp
    have hb := N.cont_amp
    unfold phi; fun_prop
  have hr : Continuous (P.raw M N) := by
    rw [funext (P.raw_id M N)]
    have h₁ := M.cont_vel
    have h₂ := N.cont_vel
    have h₃ := N.cont_amp
    unfold phi; fun_prop
  have h₄ : Continuous P.r := continuous_iff_continuousAt.mpr fun x => (P.dr x).continuousAt
  exact hm.mul (((hr.div hm fun x => (P.mass_pos M N x).ne').sub
    (continuous_const.mul h₄)).pow 2)

theorem save :
    Integrable (P.gain M N) volume ∧
    (∫ x, P.gain M N x) ≤ (1.234+0.15*h P.d)*P.energy M N := by
  have h₁ := (P.max4 M N).scale (by norm_num : 0 ≤ (1.01:ℝ))
  have h₂ := (P.tail_bound M N).scale (by norm_num : 0 ≤ (101:ℝ))
  apply Bound.apply _ (P.gain_cont M N) (fun x => mul_nonneg (P.mass_pos M N x).le (sq_nonneg _))
  apply ((h₁.add h₂).scale (by norm_num : 0 ≤ (2000/1989:ℝ))).mono
  · intro x
    have hq := P.gain_step M N x
    unfold change at hq
    linarith only [hq,mul_nonneg (P.pos x).le (sq_nonneg (P.main M N x-100*P.tail M N x))]
  have he := add_nonneg (mul_nonneg P.pm.le (sq_nonneg M.ν)) (mul_nonneg P.pn.le (sq_nonneg N.ν))
  unfold energy
  linarith only [mul_le_mul_of_nonneg_right P.numerical he]

#print axioms save
end Pair
end AppendixE.Fit
