import EEndStiffness
import EEndKeep

/-! A single tail variance estimate. Centering the entire exterior
tail at p+1.5, then discarding points past the farther endpoint,
gives the needed second moment throughout the late range. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open Real Set MeasureTheory AppendixD.Bayes NormalTail
set_option maxHeartbeats 2400000

theorem polynomial_tail {x : ℝ} (hx : 2.70 ≤ x) :
    (25+(5*x+1.5)^2-2.25)*Q x ≤ 5*(5*x+3)*φ x := by
  have hp : 0 < x := by linarith
  have hv : (25+(5*x+1.5)^2-2.25)*Cubic.D x ≤ 5*(5*x+3)*Cubic.C x := by
    unfold Cubic.D Cubic.C
    have hh := sub_nonneg.mpr hx
    linarith only [hh,pow_nonneg hh 2,pow_nonneg hh 3,pow_nonneg hh 4,pow_nonneg hh 5]
  apply le_of_mul_le_mul_left _ (show 0 < Cubic.C x by unfold Cubic.C;positivity)
  linarith only [mul_le_mul_of_nonneg_right hv (phi_pos x).le,
    mul_le_mul_of_nonneg_left (Cubic.upper x)
      (show 0 ≤ 25+(5*x+1.5)^2-2.25 by linarith [sq_nonneg (5*x+1.5)])]

theorem all_tail {p : ℝ} (hp : 13.50 ≤ p) : keep p (p+1.5) ≤ 0.04*2.25*tail p := by
  rw [formula,tail_eq]
  have h := polynomial_tail (show 2.70 ≤ p/5 by linarith)
  linarith only [h]

theorem truncate {z : ℝ} (hp : 13.50 ≤ left z) :
    (∫ x, (x-(left z+1.5))^2 ∂group z) ≤ 2.25*M z := by
  let c := left z+1.5
  have hd : Disjoint (Ioc (left z) (right z)) (Ioi (right z)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  have hs : 0.04*(∫ x, (x-c)^2 ∂group z)+keep (right z) c = keep (left z) c := by
    unfold keep group
    rw [←mul_add,←setIntegral_union hd measurableSet_Ioi (AppendixD.Force.shift_int c).integrableOn
      (AppendixD.Force.shift_int c).integrableOn,Ioc_union_Ioi_eq_Ioi (ordered z).le]
  have ht : 2.25*tail (right z) ≤ ∫ x in Ioi (right z), (x-c)^2 ∂source := by
    rw [mul_comm,tail,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _).integrableOn
      (AppendixD.Force.shift_int c).integrableOn measurableSet_Ioi
    intro x hx
    have hh : 1.5 ≤ x-c := by unfold c;linarith [length z,width_bound z,mem_Ioi.mp hx]
    linarith only [pow_le_pow_left₀ (by norm_num) hh 2]
  have hv := all_tail hp
  unfold c keep at *
  linarith only [hs,ht,hv,mass_tail z]

theorem optimal_origin (z c : ℝ) :
    P z ≤ (k z)^2*(∫ x, (x-c)^2 ∂group z) := by
  let a := k z*(b z-c)
  have hj : Integrable (fun x => (v z x)^2) (group z) := int_group z ((v_cont z).pow 2)
  have hi : Integrable (fun x => v z x) (group z) := int_group z (v_cont z)
  have he : (fun x => (k z)^2*(x-c)^2) =
      (fun x => (v z x)^2+2*a*v z x+a^2) := by funext x;unfold a v;ring
  have hs : Integrable (fun x => (v z x)^2+2*a*v z x) (group z) := hj.add (hi.const_mul _)
  rw [←integral_const_mul,he,integral_add hs (integrable_const _),
    integral_add hj (hi.const_mul _), integral_const_mul,centered,mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem variance17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) : u z ≤ 0.0031 := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];exact hu
  have hv := pow_le_pow_left₀ (abs_nonneg _) (k_bound hz) 2
  rw [sq_abs] at hv
  have hs := (optimal_origin z _).trans (mul_le_mul hv
    (truncate (z:=z) (by linarith [left17 hl hu])) (integral_nonneg fun _ => sq_nonneg _)
    (by norm_num))
  rw [u,div_le_iff₀ (m_pos z)]
  linarith only [hs,m_pos z]

#print axioms variance17
end AppendixE.End.Ref.Late
