import EBand
import EStateLaw

/-! Charging for the last group. We may reserve the hinge on every
eligible edge, whether or not it is the last. -/
noncomputable section
namespace AppendixE
open Set Ref AppendixD.Force
set_option maxHeartbeats 1700000
variable {e : Edge}

def Edge.changeMass (e : Edge) := G e.q - G (e.w-3.18)
def Edge.hinge (e : Edge) :=
  if 7.30 ≤ e.w then 0.014*max e.changeMass 0 else 0

theorem Edge.hinge_nonneg (e : Edge) : 0 ≤ e.hinge := by
  unfold Edge.hinge
  split
  · exact mul_nonneg (by norm_num) (le_max_right _ _)
  exact le_rfl

theorem Admissible.reserve (he : Admissible e) (hz : e.z ≤ 0) :
    e.hinge + e.penalty ≤ mu e.z * e.density * (e.d-delta e.z)^2 := by
  have hn := he.within.mean.1
  have hu := upper_left ⟨hn,hz⟩
  have hp : e.penalty = 0.09 * e.density * (e.d-delta e.z)^2 := by
    unfold Edge.penalty pen coeff
    rw [ite_eq_right hz.not_gt]
    rfl
  have hb : 0.09 ≤ mu e.z := by
    linarith only [mu_lower (z:=e.z) (B:=3.75) (abs_le.mpr ⟨hn,by linarith⟩) (by norm_num)]
  have hs : e.penalty ≤ mu e.z * e.density * (e.d-delta e.z)^2 := by
    rw [hp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb e.weight.le) (sq_nonneg _)
  unfold Edge.hinge
  split
  case isFalse => rwa [zero_add]
  rename_i hw
  rcases le_or_gt e.q (e.w-3.18) with hq|hq
  · have ht : e.changeMass ≤ 0 := sub_nonpos.mpr (stateLaw.strict.monotone hq)
    rwa [max_eq_right ht,mul_zero,zero_add]
  rw [max_eq_left (show 0 ≤ e.changeMass from sub_nonneg.mpr (stateLaw.strict.monotone hq.le)),hp]
  have hv := (abs_le.mp he.midpoint).2
  have hm : -0.26 ≤ e.z := by linarith only [hw,hq,hv]
  have ha : 0.0939 ≤ mu e.z := by
    linarith only [mu_lower (z:=e.z) (B:=0.26) (abs_le.mpr ⟨hm,by linarith⟩) (by norm_num)]
  have hd : 7.30 ≤ e.d := by unfold Edge.d; linarith
  have hΔ : (7.30-6.5385)^2 ≤ (e.d-delta e.z)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hd,hu]) 2
  have hg : e.changeMass ≤ e.density*0.13 := by
    apply le_trans (G_bound (c:=e.density) hq.le ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith only [hw,hv,hz]) e.weight.le
    intro x hx
    apply gamma_anti
    change |e.z+(e.w-e.z)/2| ≤ x
    exact abs_le.mpr ⟨by linarith only [hm,hw,hx.1],by linarith only [hw,hz,hx.1]⟩
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha e.weight.le)
    (sq_nonneg (e.d-delta e.z))
  linarith only [ht,mul_le_mul_of_nonneg_left hΔ e.weight.le,hg,e.weight]

theorem Admissible.terminal (he : Admissible e) (hz : 0 < e.z) :
    ∃ b : Face, b.Valid e ∧ e.hinge = b.rate*e.changeMass ∧
      e.penalty = mu e.z*e.density*(e.d-delta e.z)^2 := by
  have ht : e.penalty = mu e.z*e.density*(e.d-delta e.z)^2 := by
    unfold Edge.penalty pen coeff
    rw [ite_eq_left hz]
    rfl
  have hv := he.within.mean.2
  unfold Edge.hinge
  split
  case isFalse => exact ⟨.outer,⟨hz.le,hv⟩,by simp [Face.rate],ht⟩
  rcases _root_.le_total e.changeMass 0 with hm|hm
  · exact ⟨.outer,⟨hz.le,hv⟩,by simp [Face.rate,max_eq_right hm],ht⟩
  exact ⟨.terminal,⟨hz.le,hv⟩,by simp [Face.rate,max_eq_left hm],ht⟩

#print axioms Admissible.reserve
end AppendixE
