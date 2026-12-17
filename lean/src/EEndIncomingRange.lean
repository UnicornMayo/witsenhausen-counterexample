import EEndIncoming
import EEndAlphaRanges

/-! An affine lower bound for the radial part of the spacing is enough
to place the incoming overlap center at or above 2.70. -/
noncomputable section
namespace AppendixE.End.Ref
open Real Set
set_option maxHeartbeats 2300000

theorem all_gaps {z : ℝ} (hz : |z| ≤ 26) : N z-z ≤ 8.02 := by
  apply Log.hi (show z ∈ Icc (-26:ℝ) 26 from abs_le.mp hz)
  · linarith only [Log.rhi (z:=-26) (t:=3.60) (by norm_num) (by norm_num),
      Log.rhi (z:=-(-26)-8.02) (t:=3.82) (by norm_num) (by norm_num)]
  linarith only [Log.rhi (z:=26) (t:=4.09) (by norm_num) (by norm_num),
    Log.rhi (z:=-26-8.02) (t:=3.88) (by norm_num) (by norm_num)]

theorem incoming_gaps {z : ℝ} (hl : -26 ≤ z) (hh : z ≤ 10) : N z-z ≤ 7.40 := by
  apply Log.hi (show z ∈ Icc (-26:ℝ) 10 from ⟨hl,hh⟩)
  · linarith only [Log.rhi (z:=-26) (t:=3.594) (by norm_num) (by norm_num),
      Log.rhi (z:=-(-26)-7.40) (t:=3.805) (by norm_num) (by norm_num)]
  linarith only [Log.rhi (z:=10) (t:=3.52) (by norm_num) (by norm_num),
    Log.rhi (z:=-10-7.40) (t:=3.37) (by norm_num) (by norm_num)]

theorem linear_R (z : ℝ) : 0.752+0.031*(z+6.8) ≤ R z-2.244 := by
  unfold R
  rw [add_sub_cancel_left]
  apply le_sqrt_of_sq_le
  linarith only [sq_nonneg (0.752*((z+6.8)*5/106)-0.031*106/5),
    sq_nonneg ((z+6.8)*5/106)]

theorem linear_R' (z : ℝ) : 0.752-0.031*(z+6.8) ≤ R z-2.244 := by
  unfold R
  rw [add_sub_cancel_left]
  apply le_sqrt_of_sq_le
  linarith only [sq_nonneg (0.752*((z+6.8)*5/106)+0.031*106/5),
    sq_nonneg ((z+6.8)*5/106)]

theorem linear_gap (z : ℝ) : 5.992-0.062*z ≤ 1.031*(N z-z) := by
  have hs := step z
  unfold left right at hs
  linarith only [hs,linear_R' z,linear_R (-N z)]

theorem mirror_right (z : ℝ) : right (-N z) = -right z := by
  have hs := step z
  unfold left right at *
  linarith

theorem center_range {z : ℝ} (hz : |z| ≤ 26) (_hl : L z ≤ 0) (hh : z ≤ 10) :
    -L z/(N z-z) ≤ 1 ∧ 2.70 ≤ (N z-z)/2- -L z/(N z-z) := by
  have hd := Log.low z
  have hp : 0 < N z-z := by linarith
  rw [div_le_iff₀ hp,le_sub_comm,div_le_iff₀ hp]
  rcases _root_.le_total 0 (right z) with h|h
  · have hs := Log.arbitrary (abs_le.mp hz).1 hh h
    exact ⟨by linarith,by linarith [sq_nonneg (N z-z-6.512)]⟩
  have hq : 0 ≤ right (-N z) := by rw [mirror_right];linarith
  have ht := center_mass_le hq
  have hw := width_mono (center_left hq)
  rw [reflected] at hw
  have hw' := hw.trans ((width_mono (show |-z| ≤ 26 by rwa [abs_neg])).trans width26)
  rw [mirror_right,flip_log] at ht
  have he : -L z ≤ (-z-3.244)*7.70/25 := by
    have h₁ : -right z ≤ -z-3.244 := by unfold right;linarith [floor z]
    linarith only [ht,mul_le_mul_of_nonneg_left hw' (neg_nonneg.mpr h),h₁]
  have h₁ := (abs_le.mp hz).1
  have hg := linear_gap z
  exact ⟨by linarith,by linarith only [he,hg,h₁,sq_nonneg (N z-z-7.35)]⟩

theorem negative_log {z : ℝ} (hz : |z| ≤ 26) (hl : L z < 0) :
    alpha z ≤ 0.48 ∧ beta z ≤ 0.48 := by
  have hh : z ≤ 10 := by
    by_contra! hn
    exact hl.not_ge (log_pos (by linarith))
  obtain ⟨h₁,h₂⟩ := center_range hz hl.le hh
  have hp : 0 < N z-z := by linarith [Log.low z]
  have he : 2*((N z-z)/2)* -(-L z/(N z-z))=L z := by field_simp
  have hs := Heat.Upper.bounds (a:=(N z-z)/2)
    (by linarith [Log.low z]) (by linarith [incoming_gaps (abs_le.mp hz).1 hh])
    (div_nonneg (neg_nonneg.mpr hl.le) hp.le) h₁ he rfl h₂
  rwa [show 2*((N z-z)/2)=N z-z by ring] at hs

#print axioms negative_log
end AppendixE.End.Ref
