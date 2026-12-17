import EEndReference
import DScoreSource
import DForceSource

/-! Lower bound on the log mass ratio from a comparison of two survival
functions. The ratio is only needed once the starting mean exceeds 13.78. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes AppendixD.Switch
open NormalTail (Q φ mills mills_upper)
set_option maxHeartbeats 1800000

def group (z : ℝ) := source.restrict (Ioc (left z) (right z))
def M (z : ℝ) := (group z).real univ
def tail (x : ℝ) := source.real (Ioi x)
def L (z : ℝ) := log (M z / M (N z))

theorem ordered (z : ℝ) : left z < right z := by
  unfold left right; linarith [floor z,floor (-z)]

theorem length (z : ℝ) : right z - left z = width z := by
  unfold left right width; ring

theorem width_bound (z : ℝ) : 6.488 ≤ width z := by
  unfold width; linarith [floor z,floor (-z)]

theorem mass_eq (z : ℝ) : M z = source.real (Ioc (left z) (right z)) := by
  unfold M group
  rw [measureReal_def,Measure.restrict_apply_univ,measureReal_def]

theorem m_integral (z : ℝ) : M z = ∫ x in left z..right z, γ x := by
  have h := source_set (s:=Ioc (left z) (right z)) measurableSet_Ioc (fun _ => 1)
  rw [mass_eq,intervalIntegral.integral_of_le (ordered z).le]
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

theorem γ_cont : Continuous γ := by unfold γ φ; fun_prop

theorem m_pos (z : ℝ) : 0 < M z := by
  rw [m_integral]
  apply intervalIntegral.integral_pos (ordered z) γ_cont.continuousOn
  · exact fun x _ => (γ_pos x).le
  exact ⟨left z,left_mem_Icc.mpr (ordered z).le,γ_pos _⟩

theorem tail_eq (x : ℝ) : tail x = Q (x/5) := by
  rw [←source_tail x,tail]
  have h := source_set (s:=Ioi x) measurableSet_Ioi (fun _ => 1)
  have h' := source_set (s:=Ici x) measurableSet_Ici (fun _ => 1)
  rw [integral_Ici_eq_integral_Ioi (μ:=volume)] at h'
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h.trans h'.symm

theorem mass_tail (z : ℝ) : M z + tail (right z) = tail (left z) := by
  rw [mass_eq,tail,tail]
  have hd : Disjoint (Ioc (left z) (right z)) (Ioi (right z)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  rw [←measureReal_union hd measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi (ordered z).le]

theorem mass_next (z : ℝ) : M (N z)+tail (right (N z)) = tail (right z) := by
  simpa only [step] using mass_tail (N z)

theorem ratio_low {q s : ℝ} (hl : 10.544 ≤ q) (hs : 6.488 ≤ s-q) :
    (1+exp 3.5)*tail s ≤ tail q := by
  have hq : 0 < q := by linarith
  have hsp : 0 < s := by linarith
  have hφ : 0 < φ (s/5) := NormalTail.phi_pos _
  have he : exp 3.56 ≤ exp ((s^2-q^2)/50) := by
    rw [exp_le_exp]
    nlinarith only [mul_le_mul hl hs (by linarith) hq.le, sq_nonneg (s-q-6.488),hs]
  have hk : 1+exp 3.5 ≤ exp 3.56 := by
    rw [show (3.56:ℝ) = 0.06+3.5 by norm_num,exp_add]
    have hh : 16.7 ≤ exp 3.5 := by
      calc
        _ ≤ exp 1 ^ 3 := (by
          exact (by norm_num : (16.7:ℝ) ≤ 2.7^3).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3))
        _ ≤ _ := by rw [←exp_nat_mul,exp_le_exp]; norm_num
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp 0.06) (exp_pos 3.5).le,hh]
  have hex : (1+exp 3.5)*φ (s/5) ≤ φ (q/5) := by
    apply (mul_le_mul_of_nonneg_right (hk.trans he) hφ.le).trans_eq
    unfold φ
    rw [mul_left_comm,←exp_add]
    ring_nf
  rw [tail_eq,tail_eq]
  have ht : 0 ≤ Q (s/5) := by rw [←tail_eq,tail]; exact measureReal_nonneg
  have hm : 1+(q/5)^2 ≤ q/5*(s/5) := by
    nlinarith only [mul_le_mul hl hs (by linarith) hq.le]
  apply le_trans _ (mills (q/5))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((1+exp 3.5)*Q (s/5))*(q/5*(s/5)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = q/5*((1+exp 3.5)*(s/5*Q (s/5))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (mills_upper _) (by positivity : 0 ≤ 1+exp 3.5)).trans hex)
      (by positivity)

theorem log_lower {z : ℝ} (hz : 7.30 ≤ z) : 3.5 ≤ L (N z) := by
  let q := right z
  let s := right (N z)
  have hq : 10.544 ≤ q := by unfold q right; linarith [floor z]
  have hs : 6.488 ≤ s-q := by unfold s q; rw [←step z,length]; exact width_bound _
  have ht : 0 ≤ tail (right (N (N z))) := measureReal_nonneg
  have hu : M (N (N z)) ≤ tail s := by unfold s; linarith only [mass_next (N z),ht]
  have h := ratio_low hq hs
  unfold L
  rw [le_log_iff_exp_le (div_pos (m_pos _) (m_pos _)), le_div_iff₀ (m_pos _)]
  unfold s at hu
  unfold s q at h
  linarith only [h,mass_next z,mul_le_mul_of_nonneg_left hu (exp_pos 3.5).le]

#print axioms log_lower
end AppendixE.End.Ref
