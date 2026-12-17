import XContinue
import EEndRatio
import EEndSkew
import EEndHeatUpper

/-! The coefficient and moment estimates supply both numerical cubic bounds. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 1800000

theorem int_A (z : ℝ) : Integrable (fun x => (N z-z-x)*Heat.w (N z-z) (L z) x) volume := by
  convert Heat.int_poly (N z-z) (L z) (N z-z) (-1) 0 0 0 using 1
  funext x
  unfold AppendixA.Free.quartic
  ring

theorem coeff_signs {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) :
    (0 ≤ alpha z ∧ 0 ≤ beta z) ∧ (0 ≤ alpha (-N z) ∧ 0 ≤ beta (-N z)) := by
  have hd : 6.48 ≤ N z-z := by linarith [gap_lower z]
  refine ⟨Heat.nonnegative hd (below hl hu) (log_upper hl hu),?_⟩
  unfold alpha beta
  rw [reflected,flip_log,show -z - -N z = N z-z by ring]
  exact Heat.nonnegative hd (below hl hu) (by rw [abs_neg];exact log_upper hl hu)

theorem coeff_full {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 35) :
    1.04 ≤ stiffness (N z) ∧ 0 ≤ beta (-N z) ∧ 0 ≤ beta (N z) ∧ beta (N z) ≤ 0.03 := by
  have hh : 13.78 ≤ N z := by linarith [gap_lower z]
  obtain ⟨h₁,h₂⟩ := (coeff_signs hl (hu.trans (by norm_num))).2
  obtain ⟨h₃,h₄⟩ := (coeff_signs (by linarith : 7.30 ≤ N z) (top₂ hu)).1
  exact ⟨by unfold stiffness; linarith,h₂,h₄,Heat.beta_upper (after hh) (by linarith [log_lower hl])⟩

theorem b_skew {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) :
    b z ∈ Icc (left z) (right z) ∧
    (∫ x, x-b z ∂group z) = 0 ∧ 0 ≤ ∫ x, (x-b z)^3 ∂group z := by
  let c := (left z+right z)/2
  let t := (right z-left z)/2
  have hp : 0 ≤ c := by
    unfold c left right
    linarith [upper (-z) (by linarith) (by linarith),floor z]
  have hh := mean_skew hp (show 0 < t by unfold t; linarith [ordered z])
  rw [show c-t=left z by unfold t c; ring,show c+t=right z by unfold t c; ring] at hh
  have h : b z = conditionalMean c t := by
    have h₁ : (∫ x, x-conditionalMean c t ∂group z) = 0 := hh.2.1
    rw [integral_sub (int_group z continuous_id') (integrable_const _),integral_const,smul_eq_mul] at h₁
    rw [b,div_eq_iff (m_pos _).ne',mul_comm (conditionalMean _ _)]
    exact sub_eq_zero.mp h₁
  rw [h]
  exact hh

theorem moments {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) (hd : 1.04 ≤ stiffness z) :
    (∫ x, v z x ∂group z) = 0 ∧ 0 ≤ skew z ∧ skew z ≤ (10/26)*P z := by
  obtain ⟨hb,hb₁,hb₃⟩ := b_skew hl hu
  have hd' : 0 < stiffness z := by linarith
  have hk : 0 ≤ k z := by unfold k;positivity
  refine ⟨?_,?_,?_⟩
  · unfold v
    rw [integral_const_mul,hb₁,mul_zero]
  · unfold skew v
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact mul_nonneg (by positivity) hb₃
  rw [skew,P,←integral_const_mul]
  apply integral_mono_ae (int_group z ((v_cont z).pow 3))
    (int_group z (continuous_const.mul ((v_cont z).pow 2)))
  filter_upwards [ae_restrict_mem (μ:=source) (measurableSet_Ioc (a:=left z) (b:=right z))] with x hx
  have hv : v z x ≤ 10/26 := by
    unfold v k
    rw [div_mul_eq_mul_div,div_le_iff₀ hd']
    linarith [hb.1,hx.2,length z,(widths hl).1,below hl hu]
  change (v z x)^3 ≤ 10/26*(v z x)^2
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (v z x))]

theorem terminal_neg {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26) :
    terminalCorrection (N (N (N z))) ≤ 0 := by
  have hy : 7.30 ≤ N (N z) := by linarith [gap_lower z,gap_lower (N z)]
  have hp := (coeff_signs hy (top₂ (top₁ hu))).2.1
  apply integral_nonpos
  intro x
  exact neg_nonpos.mpr (div_nonneg (by positivity) (by linarith))

#print axioms coeff_full
#print axioms moments
end AppendixE.End.Ref
end

/-! The numerical hypotheses on the two full groups recover the previous
specialized conclusion without using its proof. -/
noncomputable section
namespace WitsExt.Continuation
open MeasureTheory Real Set AppendixD.Bayes AppendixE.End.Ref
set_option maxHeartbeats 1600000

theorem cubic_bounds_numerical {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 35) :
    CubicBounds (N z) 0.012 := by
  obtain ⟨hd,hin,_,ho⟩ := coeff_full hl hu
  obtain ⟨_,hk,hk'⟩ := moments (by linarith [gap_lower z] : 7.30 ≤ N z) (top₂ hu) hd
  refine ⟨by norm_num, (le_trans (by norm_num : (0.012:ℝ) ≤ 1.04) hd), ?_, ?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hin) (div_nonneg hk (m_pos _).le)
  · have hp : 0 ≤ P (N z) := integral_nonneg (fun _ => sq_nonneg _)
    change beta (N z) * (skew (N z) / M (N z)) ≤ 0.012 * u (N z)
    rw [u, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right (m_pos (N z))]
    linarith only [mul_le_mul_of_nonneg_right ho hk, hk', hp]

theorem numerical {z c : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26) (hc : c ≤ 0) (ε : ℝ) :
    -U z c ε ≤ continuationBound z ε := by
  have hy : 7.30 ≤ N z := by linarith [gap_lower z]
  have hw : 7.30 ≤ N (N z) := by linarith [gap_lower (N z)]
  have hm := midpoint hw (top₂ (top₁ hu))
  rw [add_comm (N (N (N z)))] at hm
  exact reference_continuation (cubic_bounds_numerical hl (hu.trans (by norm_num)))
    (cubic_bounds_numerical hy (top₁ hu)) hm hc ε

theorem numerical_actual {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26) (ε : ℝ) :
    -(potential z + (∫ x, δ z x ∂group z) - ε - 0.16691*tail (right z)) ≤
      continuationBound z ε := by
  rw [potential, ite_eq_left (by linarith : 0 < z)]
  have h := numerical hl hu (terminal_neg hl hu) ε
  unfold U credit at h
  linarith only [h]

#print axioms numerical
#print axioms numerical_actual
end WitsExt.Continuation
