import EEndLate

/-! The reference control cost in the exterior range by a single
Gaussian tail moment bound and a polynomial with nonnegative coefficients. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set AppendixD.Bayes NormalTail
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

theorem formula (q a : ℝ) :
    keep q (q+a) = 0.04*((25+(q+a)^2)*Q (q/5)-5*(q+2*a)*φ (q/5)) := by
  have he : (∫ x in Ioi q, (x-(q+a))^2 ∂source) =
      ∫ x, (x-(q+a))^2 ∂AppendixD.Force.right (5*(q/5)) := by
    rw [show 5*(q/5)=q by ring,AppendixD.Force.right,AppendixD.Force.gamma_int measurableSet_Ioi,
      AppendixD.Force.gamma_int measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  rw [keep,he,AppendixD.Force.tail_int]
  have h (t : ℝ) : (5*t-(q+a))^2*φ t =
      25*raw 2 t-10*(q+a)*raw 1 t +(q+a)^2*φ t := by unfold raw; ring
  simp_rw [h]
  have h₁ : IntegrableOn (fun t => 25*raw 2 t-10*(q+a)*raw 1 t) (Ici (q/5)) :=
    (((int_raw 2).const_mul _).sub ((int_raw 1).const_mul _)).integrableOn
  rw [integral_add h₁ (int_phi.const_mul _).integrableOn,
    integral_sub ((int_raw 2).const_mul _).integrableOn ((int_raw 1).const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul,(NormalTail.moments _).2.1,(NormalTail.moments _).1]
  unfold Q
  ring

theorem gap_cap {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    N z-right z ≤ 3.542+0.042*(z-17) := by
  let q := right z
  let A := 3.542+0.042*(z-17)
  have hx := Term.radii hl hu
  have hq : q ≤ 20.748+1.038*(z-17) := by unfold q right;linarith [hx.2]
  have hp : 0 ≤ q+A-6.8 := by unfold q A right;linarith [hx.1]
  have hh : R (-(q+A)) ≤ A := by
    unfold R
    rw [←le_sub_iff_add_le',sqrt_le_left (by unfold A;linarith)]
    have ht : q+A-6.8 ≤ 17.49+1.08*(z-17) := by unfold A;linarith
    have hs := pow_le_pow_left₀ hp ht 2
    unfold A at *
    linarith only [hl,hs,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [sub_le_iff_le_add',←left_strict.le_iff_le,step]
  change q ≤ left (q+A)
  unfold left
  linarith

theorem monotone_cost {q a b : ℝ} (hq : 20 ≤ q) (ha : 3 ≤ a) (hab : a ≤ b) :
    keep q (q+a) ≤ keep q (q+b) := by
  have h₁ := mills (q/5)
  rw [div_le_iff₀ (by positivity)] at h₁
  have hp : 0 < Q (q/5) := AppendixD.Force.Q_pos (by linarith)
  have hh : 10*φ (q/5) ≤ (2*q+a+b)*Q (q/5) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < q)
    have h₂ := mul_le_mul hq (by linarith : 6 ≤ a+b) (by linarith) (by linarith)
    have h₃ : 50 ≤ q*(a+b) := by linarith only [h₂]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ hp.le]
  rw [formula,formula]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab)]

def major (τ : ℝ) := 3.542+0.042*τ

set_option maxHeartbeats 8500000 in
theorem polynomial {q τ : ℝ} (hq : 20.747+τ ≤ q) (ht : 0 ≤ τ) :
    0.04*(25+(q+major τ)^2)*5*Cubic.D (q/5) ≤
      (0.325+0.013*τ+(q+2*major τ))*Cubic.C (q/5) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hq
  unfold major Cubic.D Cubic.C
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem keep17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    keep (right z) (N z) ≤ γ (right z)*(0.325+0.013*(z-17)) := by
  let q := right z
  let τ := z-17
  have ht : 0 ≤ τ := by unfold τ;linarith
  have hq : 20.747+τ ≤ q := by unfold τ q right;linarith [(Term.radii hl hu).1]
  have hg : 3 ≤ N z-q := by
    unfold q right
    linarith [gap z,floor (-N z)]
  have hh := monotone_cost (by linarith : 20 ≤ q) hg (gap_cap hl hu)
  rw [show q+(N z-q)=N z by ring] at hh
  apply le_trans hh
  change keep q (q+major τ) ≤ γ q*(0.325+0.013*τ)
  rw [formula]
  unfold γ AppendixD.Force.gamma
  rw [AppendixD.Switch.phi_eq]
  have hp : 0 < q := by linarith
  have hs : 0 < Cubic.C (q/5) := by unfold Cubic.C;positivity
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left (Cubic.upper (q/5)) (show 0 ≤ 0.04*(25+(q+major τ)^2) by positivity),
    mul_le_mul_of_nonneg_right (polynomial hq ht) (phi_pos (q/5)).le]

#print axioms keep17
end AppendixE.End.Ref.Late
