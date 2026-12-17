import EEndMiddleBounds
import EEndMiddlePoly

/-! The error from removing the last neighbor, and the saving from
using the next reference predictor instead of its mean. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set
set_option maxHeartbeats 2600000

theorem removal_strip_middle {A a B U t : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hB' : B ≤ 0.030) (hU : 0 ≤ U) (hU' : U ≤ 0.004)
    (ht : |t| ≤ 0.153) :
    -0.0002 ≤ loss A a B U t ∧
    loss A a B U t ≤ A+0.32*U^2+(costP a U+0.153*B)*0.153^2 := by
  have ht' : t^2 ≤ 0.153^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hc := cubic ht hU (by linarith)
  have hp : 0 ≤ costP a U := by unfold costP;positivity
  have hsq : |3*B*(t^2-U)-3.28*U*t| ≤ 0.0043 := by
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul (3.28*U) t,abs_of_nonneg (show 0 ≤ 3*B by positivity),
      abs_of_nonneg (show 0 ≤ 3.28*U by positivity)]
    have hs : |t^2-U| ≤ 0.153^2 := abs_le.mpr ⟨by linarith [sq_nonneg t],by linarith⟩
    exact (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hB' (by norm_num : (0:ℝ) ≤ 3)) hs
        (abs_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hU' (by norm_num : (0:ℝ) ≤ 3.28)) ht
        (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have hb := mul_le_mul hB' hc (abs_nonneg _) (by norm_num)
  rw [←abs_of_nonneg hB,←abs_mul] at hb
  have hh := pow_le_pow_left₀ (abs_nonneg _) hsq 2
  rw [sq_abs] at hh
  unfold loss
  constructor
  · have hs : (4*U-0.64)*U*t^2 ≥ -0.64*0.004*0.153^2 := by
      have h₁ : 0.64-4*U ≤ 0.64 := by linarith
      linarith only [mul_le_mul (mul_le_mul h₁ hU' hU (by norm_num)) ht'
        (sq_nonneg _) (by norm_num)]
    linarith only [hA,hh,hs,(abs_le.mp hb).1,mul_nonneg hp (sq_nonneg t),sq_nonneg U]
  have hs : (4*U-0.64)*U*t^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hU) (sq_nonneg _)
  linarith only [hs,mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hB,
    mul_le_mul_of_nonneg_left ht' hp,sq_nonneg (3*B*(t^2-U)-3.28*U*t)]

variable {z p : ℝ}

def moment (z : ℝ) := 0.036^2*variance z
def fee (z : ℝ) := max 0.0002 (atom z+0.32*(moment z)^2+
  (costP (slope2 z) (moment z)+0.153*slope3 z)*0.153^2)
def error (z : ℝ) :=
  M z*(moment z*(costP (slope2 z) (moment z)+0.278*slope3 z))+εBound z (fee z)
def saving2 (z : ℝ) := 0.00078*M z*variance z

theorem u_le (hz : |z| ≤ 26) : u z ≤ moment z := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (k_bound hz) 2
  rw [sq_abs] at hs
  rw [u_eq]
  exact mul_le_mul_of_nonneg_right hs (variance_pos _)

theorem monoP (hz : |z| ≤ 26) (ha : alpha z ≤ slope2 z) :
    costP (alpha z) (u z) ≤ costP (slope2 z) (moment z) := by
  have h₁ := (nominal_signs hz).1
  have h₂ := h₁.trans ha
  have h₃ := (u_pos z).trans (u_le hz)
  unfold costP
  exact mul_le_mul (by linarith [u_le hz]) ha h₁ (by positivity)

theorem E_le (hz : |z| ≤ 26) (ha : alpha z ≤ slope2 z) (hb : beta z ≤ slope3 z)
    (hu : moment z ≤ 0.004) : E z (εBound z (fee z)) ≤ error z := by
  have h₁ := (nominal_signs hz).1.trans ha
  have h₂ := (nominal_signs hz).2.trans hb
  have h₃ := (u_pos z).trans (u_le hz)
  have h₄ := u_pos z
  apply (removal_mean hz _).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (m_pos z).le
  rw [lossBound]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h₄) (mul_le_mul_of_nonneg_right (u_le hz) ?_)
  · linarith only [hb,monoP hz ha,mul_nonpos_of_nonpos_of_nonneg
      (show 4*u z-0.32 ≤ 0 by linarith [u_le hz]) h₄]
  unfold costP
  positivity

theorem debit_le (hl : 7.30 ≤ z) (hu : z < 17) (hp : z-4.81 ≤ p) (hp' : p ≤ z-1.90)
    (hA : A z ≤ atom z) (ha : alpha z ≤ slope2 z) (hb : beta z ≤ slope3 z)
    (hb' : slope3 z ≤ 0.030) (hv : moment z ≤ 0.004) :
    ∀ x ∈ uIcc (left z) p, |δ z x| ≤ fee z := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];linarith
  have ht : left z ≤ z-1.90 := by unfold left;linarith [floor (-z)]
  have hq : R (-z) ≤ R (-17) := mono_R (by
    rw [abs_of_nonpos (by linarith : -z+6.8 ≤ 0),abs_of_nonpos (by norm_num)];linarith)
  have hs : z-4.81 ≤ left z := by
    unfold left
    linarith [Log.rhi (z:=-17) (t:=3.36) (by norm_num) (by norm_num)]
  intro x hx
  obtain ⟨h₁,h₂⟩ := band hl hu
  have h₃ := le_trans (le_min hs hp) hx.1
  have h₄ := le_trans hx.2 (max_le ht hp')
  have h₅ : |v z x| ≤ 0.153 := by
    rw [v,abs_mul]
    exact (mul_le_mul (k_bound hz) (show |x-b z| ≤ 4.23 by rw [abs_le];constructor <;> linarith)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨h₆,h₇⟩ := removal_strip_middle (A_nonneg z) (nominal_signs hz).1
    (nominal_signs hz).2 (hb.trans hb') (u_pos z) ((u_le hz).trans hv) h₅
  rw [←removal_id] at h₆ h₇
  rw [abs_le,fee]
  exact ⟨neg_le.mp (by
    apply le_trans h₇
    apply le_trans _ (le_max_right _ _)
    linarith only [hA,hb,monoP hz ha,pow_le_pow_left₀ (u_pos z) (u_le hz) 2]),
    le_trans (by linarith only [h₆]) (le_max_left _ _)⟩

theorem saving2_le (hz : |z| ≤ 26) : saving2 z ≤ (stiffness z-0.012)*P z := by
  obtain ⟨h₁,h₂⟩ := k_range hz
  have hk : stiffness z*k z=0.04 := mul_div_cancel₀ _ (by linarith [stiffness26 hz])
  have hw : 0.00078 ≤ (stiffness z-0.012)*(k z)^2 := by
    linarith only [h₁,pow_le_pow_left₀ (by linarith) h₂ 2,congrArg (fun t => t*k z) hk]
  rw [saving2,P_eq]
  linarith only [mul_le_mul_of_nonneg_right hw
    (mul_nonneg (m_pos z).le (variance_pos z))]

#print axioms E_le
#print axioms debit_le
#print axioms saving2_le
end AppendixE.End.Ref.Mid
