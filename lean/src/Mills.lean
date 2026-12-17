import NormalTail

/-! Squared-polynomial tests for Gaussian tails. Integration is with respect
to the actual unnormalized Gaussian on [x, ∞). The four curvature floors
use the lower rational bound throughout a half-line. -/
open Real Set MeasureTheory NormalTail
namespace Cubic
noncomputable section
set_option maxHeartbeats 4000000

def A (x : ℝ) := x^6+6*x^5+28*x^4+72*x^3+127*x^2+126*x+58
def B (x : ℝ) := x^5+6*x^4+27*x^3+66*x^2+102*x+72
def C (x : ℝ) := x^7+6*x^6+34*x^5+102*x^4+239*x^3+342*x^2+312*x+126
def D (x : ℝ) := x^6+6*x^5+33*x^4+96*x^3+208*x^2+258*x+160

theorem moment (x : ℝ) :
    (∫ t in Ici x, raw 5 t) = (x^4+4*x^2+8)*φ x ∧
    (∫ t in Ici x, raw 6 t) = (x^5+5*x^3+15*x)*φ x+15*Q x ∧
    (∫ t in Ici x, raw 7 t) = (x^6+6*x^4+24*x^2+48)*φ x := by
  have r := recur 4 x
  have s := recur 5 x
  have t := recur 6 x
  norm_num [show raw 4 x = x^4*φ x from rfl,
    show raw 5 x = x^5*φ x from rfl, show raw 6 x = x^6*φ x from rfl] at r s t
  have a := (moments x).2.2.1
  have b := (moments x).2.2.2
  constructor
  · linarith
  constructor
  · linarith
  · linarith [congrArg (fun y => 6*y) r]

def M (k : ℕ) (x : ℝ) := ∫ t in Ici x, raw k t

theorem values (x : ℝ) :
    M 0 x = Q x ∧ M 1 x = φ x ∧ M 2 x = x*φ x+Q x ∧
    M 3 x = (x^2+2)*φ x ∧ M 4 x = (x^3+3*x)*φ x+3*Q x ∧
    M 5 x = (x^4+4*x^2+8)*φ x ∧ M 6 x = (x^5+5*x^3+15*x)*φ x+15*Q x ∧
    M 7 x = (x^6+6*x^4+24*x^2+48)*φ x := by
  exact ⟨by simp [M,Q,raw],(moments x).1,(moments x).2.1,(moments x).2.2.1,
    (moments x).2.2.2,(moment x).1,(moment x).2.1,(moment x).2.2⟩

theorem lower (x : ℝ) : B x * φ x ≤ A x * Q x := by
  let c0 : ℝ := (4*(-x)^2-12*(-x)^3+13*(-x)^4-6*(-x)^5+1*(-x)^6)
  let c1 : ℝ := (8*(-x)^1-36*(-x)^2+52*(-x)^3-30*(-x)^4+6*(-x)^5)
  let c2 : ℝ := (4*(-x)^0-36*(-x)^1+78*(-x)^2-60*(-x)^3+15*(-x)^4)
  let c3 : ℝ := (-12*(-x)^0+52*(-x)^1-60*(-x)^2+20*(-x)^3)
  let c4 : ℝ := (13*(-x)^0-30*(-x)^1+15*(-x)^2)
  let c5 : ℝ := (-6*(-x)^0+6*(-x)^1)
  let c6 : ℝ := (1*(-x)^0)
  have it : 0 ≤ ∫ t in Ici x, c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t+c5*raw 5 t+c6*raw 6 t := by
    apply setIntegral_nonneg measurableSet_Ici
    intro t ht
    have g := mul_nonneg (sq_nonneg ((t-x)*(t-x-1)*(t-x-2))) (phi_pos t).le
    dsimp only [raw,c0,c1,c2,c3,c4,c5,c6]
    linarith only [g]
  have h0 : IntegrableOn (fun t => c0*raw 0 t) (Ici x) := ((int_raw 0).const_mul _).integrableOn
  have h1 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t) (Ici x) :=
    h0.add (((int_raw 1).const_mul c1).integrableOn)
  have h2 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t) (Ici x) :=
    h1.add (((int_raw 2).const_mul c2).integrableOn)
  have h3 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t) (Ici x) :=
    h2.add (((int_raw 3).const_mul c3).integrableOn)
  have h4 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t) (Ici x) :=
    h3.add (((int_raw 4).const_mul c4).integrableOn)
  have h5 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t+c5*raw 5 t) (Ici x) :=
    h4.add (((int_raw 5).const_mul c5).integrableOn)
  rw [
    integral_add h5 (((int_raw 6).const_mul c6).integrableOn),
    integral_add h4 (((int_raw 5).const_mul c5).integrableOn),
    integral_add h3 (((int_raw 4).const_mul c4).integrableOn),
    integral_add h2 (((int_raw 3).const_mul c3).integrableOn),
    integral_add h1 (((int_raw 2).const_mul c2).integrableOn),
    integral_add h0 (((int_raw 1).const_mul c1).integrableOn)] at it
  simp only [integral_const_mul] at it
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := values x
  unfold M at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₀,h₁,h₂,h₃,h₄,h₅,h₆] at it
  dsimp only [c0,c1,c2,c3,c4,c5,c6] at it
  unfold B A
  linarith only [it]

theorem upper (x : ℝ) : C x * Q x ≤ D x * φ x := by
  let c0 : ℝ := (4*(-x)^3-12*(-x)^4+13*(-x)^5-6*(-x)^6+1*(-x)^7)
  let c1 : ℝ := (12*(-x)^2-48*(-x)^3+65*(-x)^4-36*(-x)^5+7*(-x)^6)
  let c2 : ℝ := (12*(-x)^1-72*(-x)^2+130*(-x)^3-90*(-x)^4+21*(-x)^5)
  let c3 : ℝ := (4*(-x)^0-48*(-x)^1+130*(-x)^2-120*(-x)^3+35*(-x)^4)
  let c4 : ℝ := (-12*(-x)^0+65*(-x)^1-90*(-x)^2+35*(-x)^3)
  let c5 : ℝ := (13*(-x)^0-36*(-x)^1+21*(-x)^2)
  let c6 : ℝ := (-6*(-x)^0+7*(-x)^1)
  let c7 : ℝ := (1*(-x)^0)
  have it : 0 ≤ ∫ t in Ici x, c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t+c5*raw 5 t+c6*raw 6 t+c7*raw 7 t := by
    apply setIntegral_nonneg measurableSet_Ici
    intro t ht
    have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr (show x ≤ t from ht)) (sq_nonneg ((t-x)*(t-x-1)*(t-x-2)))) (phi_pos t).le
    dsimp only [raw,c0,c1,c2,c3,c4,c5,c6,c7]
    linarith only [g]
  have h0 : IntegrableOn (fun t => c0*raw 0 t) (Ici x) := ((int_raw 0).const_mul _).integrableOn
  have h1 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t) (Ici x) :=
    h0.add (((int_raw 1).const_mul c1).integrableOn)
  have h2 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t) (Ici x) :=
    h1.add (((int_raw 2).const_mul c2).integrableOn)
  have h3 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t) (Ici x) :=
    h2.add (((int_raw 3).const_mul c3).integrableOn)
  have h4 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t) (Ici x) :=
    h3.add (((int_raw 4).const_mul c4).integrableOn)
  have h5 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t+c5*raw 5 t) (Ici x) :=
    h4.add (((int_raw 5).const_mul c5).integrableOn)
  have h6 : IntegrableOn (fun t => c0*raw 0 t+c1*raw 1 t+c2*raw 2 t+c3*raw 3 t+c4*raw 4 t+c5*raw 5 t+c6*raw 6 t) (Ici x) :=
    h5.add (((int_raw 6).const_mul c6).integrableOn)
  rw [
    integral_add h6 (((int_raw 7).const_mul c7).integrableOn),
    integral_add h5 (((int_raw 6).const_mul c6).integrableOn),
    integral_add h4 (((int_raw 5).const_mul c5).integrableOn),
    integral_add h3 (((int_raw 4).const_mul c4).integrableOn),
    integral_add h2 (((int_raw 3).const_mul c3).integrableOn),
    integral_add h1 (((int_raw 2).const_mul c2).integrableOn),
    integral_add h0 (((int_raw 1).const_mul c1).integrableOn)] at it
  simp only [integral_const_mul] at it
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := values x
  unfold M at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇] at it
  dsimp only [c0,c1,c2,c3,c4,c5,c6,c7] at it
  unfold C D
  linarith only [it]


theorem floor {x y : ℝ} (hx : 0 ≤ x)
    (hy : (y+2)*A x < 4*x*B x) : y < -2+4*x*(Q x/φ x) := by
  have ha : 0 < A x := by unfold A; positivity
  have hp := phi_pos x
  rw [← sub_lt_iff_lt_add', ←mul_div_assoc, lt_div_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [mul_lt_mul_of_pos_right hy hp, mul_le_mul_of_nonneg_left (lower x) hx]

theorem threshold1 {x : ℝ} (h : 1 ≤ x) :
    62/100 < -2+4*x*(Q x/φ x) := by
  apply floor (by linarith)
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  apply sub_pos.mp
  unfold A B
  ring_nf
  positivity

theorem threshold2 {x : ℝ} (h : 14142/10000 ≤ x) :
    1031/1000 < -2+4*x*(Q x/φ x) := by
  apply floor (by linarith)
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  apply sub_pos.mp
  unfold A B
  ring_nf
  positivity

theorem threshold3 {x : ℝ} (h : 15811/10000 ≤ x) :
    1149/1000 < -2+4*x*(Q x/φ x) := by
  apply floor (by linarith)
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  apply sub_pos.mp
  unfold A B
  ring_nf
  positivity

theorem threshold4 {x : ℝ} (h : 1732/1000 ≤ x) :
    124/100 < -2+4*x*(Q x/φ x) := by
  apply floor (by linarith)
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  apply sub_pos.mp
  unfold A B
  ring_nf
  positivity

end
end Cubic
