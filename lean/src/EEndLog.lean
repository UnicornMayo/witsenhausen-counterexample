import EEndAlphaBox
import EEndMean
import EDelta

/-! A two-slope lower support to the log mass ratio.
For the first slope it is enough to place the conditional mean
1.2 from the near endpoint. The second just translates a fixed width. -/
noncomputable section
namespace AppendixE.End.Ref.Log
open MeasureTheory Real Set AppendixD.Switch
set_option maxHeartbeats 1950000

theorem unit_mean {m : ℝ} (hm : m ≤ 8.8) :
    0 ≤ ∫ x in m-1.2..m+3.6, (x-m)*AppendixD.Switch.γ x := by
  let F (x : ℝ) := (x-m)*AppendixD.Switch.γ x
  have hc : Continuous F := (continuous_id'.sub continuous_const).mul γ_cont
  have h₁ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1.2) : AppendixD.Switch.γ (m-x) ≤ 9*AppendixD.Switch.γ (3*x+m) := by
    have hs : (3*x+m)^2-(m-x)^2 ≤ 100 := by
      nlinarith only [mul_le_mul hm hx.2 hx.1 (by norm_num),pow_le_pow_left₀ hx.1 hx.2 2]
    have ht : exp 2 ≤ 9 := by
      rw [show (2:ℝ)=(↑(2:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 2).trans
        (by norm_num)
    refine le_trans (b:= exp 2*AppendixD.Switch.γ (3*x+m)) ?_ (mul_le_mul_of_nonneg_right ht (γ_pos _).le)
    unfold AppendixD.Switch.γ NormalTail.φ
    rw [←mul_div_assoc,mul_left_comm (exp 2),←exp_add]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold NormalTail.c;positivity)
    rw [exp_le_exp]
    linarith only [hs]
  have h₂ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1.2) : -F (m-x) ≤ 3*F (3*x+m) := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (h₁ x hx) hx.1]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1.2)
    ((show Continuous (fun x => -F (m-x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => 3*F (3*x+m)) by fun_prop).intervalIntegrable _ _) h₂
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left,sub_zero,
    ←smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add,
    mul_zero,zero_add,show (3:ℝ)*1.2+m=m+3.6 by ring] at hi
  change 0 ≤ ∫ x in m-1.2..m+3.6, F x
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ m)
    (hc.intervalIntegrable _ _)]
  linarith


def core (q : ℝ) := ∫ x in q..q+6.488, AppendixD.Switch.γ x
def prior (q : ℝ) := ∫ x in q-6.488..q, AppendixD.Switch.γ x

theorem first {q : ℝ} (hq : 0 ≤ q) (hh : q ≤ 7.6) :
    exp (0.096*q)*core q ≤ prior q := by
  have h₁ : 0 ≤ ∫ x in q..q+6.488, (x-(q+1.2))*AppendixD.Switch.γ x := by
    have hs := unit_mean (by linarith : q+1.2 ≤ 8.8)
    rw [add_sub_cancel_right] at hs
    have hc : Continuous (fun x => (x-(q+1.2))*AppendixD.Switch.γ x) := (continuous_id'.sub continuous_const).mul γ_cont
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (q+1.2+3.6))
      (hc.intervalIntegrable _ _)]
    exact add_nonneg hs (intervalIntegral.integral_nonneg (by linarith)
      (fun x hx => mul_nonneg (by linarith [hx.1]) (γ_pos _).le))
  let c := exp (0.096*q)
  let d := c*(2*q/25)
  have hd : 0 ≤ d := by unfold d c;positivity
  have he (x : ℝ) : c*AppendixD.Switch.γ x+d*((x-(q+1.2))*AppendixD.Switch.γ x) ≤ AppendixD.Switch.γ (2*q-x) := by
    have hg : AppendixD.Switch.γ (2*q-x) = c*AppendixD.Switch.γ x*exp (2*q/25*(x-(q+1.2))) := by
      unfold c AppendixD.Switch.γ NormalTail.φ
      rw [←mul_div_assoc,div_mul_eq_mul_div,mul_left_comm (exp _) NormalTail.c,←exp_add,
        mul_assoc NormalTail.c,←exp_add]
      ring_nf
    rw [hg]
    unfold d
    have hp : 0 < c := exp_pos _
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (2*q/25*(x-(q+1.2))))
      (mul_nonneg hp.le (γ_pos x).le)]
  have hi : IntervalIntegrable (fun x => (x-(q+1.2))*AppendixD.Switch.γ x) volume q (q+6.488) :=
    ((continuous_id'.sub continuous_const).mul γ_cont).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => c*AppendixD.Switch.γ x+d*((x-(q+1.2))*AppendixD.Switch.γ x)) volume q (q+6.488) :=
    ((γ_cont.intervalIntegrable _ _).const_mul c).add (hi.const_mul d)
  have hk : IntervalIntegrable (fun x => AppendixD.Switch.γ (2*q-x)) volume q (q+6.488) :=
    (γ_cont.comp (continuous_const.sub continuous_id')).intervalIntegrable _ _
  have hs := intervalIntegral.integral_mono_on (by linarith) hj hk (fun x _ => he x)
  rw [intervalIntegral.integral_add ((γ_cont.intervalIntegrable _ _).const_mul c) (hi.const_mul d),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left,show 2*q-(q+6.488)=q-6.488 by ring,
    show 2*q-q=q by ring] at hs
  exact (le_add_of_nonneg_right (mul_nonneg hd h₁)).trans hs

theorem second (q : ℝ) : exp (6.488*(q-3.244)/25)*core q ≤ prior q := by
  have hi : IntervalIntegrable (fun x => AppendixD.Switch.γ (x-6.488)) volume q (q+6.488) :=
    (γ_cont.comp (continuous_id'.sub continuous_const)).intervalIntegrable _ _
  have hs := intervalIntegral.integral_mono_on (by linarith)
    ((γ_cont.intervalIntegrable _ _).const_mul (exp (6.488*(q-3.244)/25))) hi (by
      intro x hx
      change exp (6.488*(q-3.244)/25)*AppendixD.Switch.γ x ≤ AppendixD.Switch.γ (x-6.488)
      rw [sub_eq_add_neg x,γ_shift,mul_comm]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold drift;linarith [hx.1])) (γ_pos _).le)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right,
    add_sub_cancel_right] at hs
  exact hs

theorem core_pos (q : ℝ) : 0 < core q := by
  apply intervalIntegral.integral_pos (by linarith) γ_cont.continuousOn (fun x _ => (γ_pos x).le)
  exact ⟨q,left_mem_Icc.mpr (by linarith),γ_pos _⟩

theorem γ_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : AppendixD.Switch.γ y ≤ AppendixD.Switch.γ x := by
  unfold AppendixD.Switch.γ NormalTail.φ
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by unfold NormalTail.c;positivity)
  rw [exp_le_exp]
  linarith only [pow_le_pow_left₀ hx hy 2]

theorem inclusive {z : ℝ} (hl : 0 ≤ left z) :
    M z ≤ (width z/6.488)*core (left z) := by
  let p := left z
  let q := p+6.488
  have hq : p ≤ q := by unfold q;linarith
  have hs : q ≤ right z := by unfold q p;linarith [length z,width_bound z]
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hq
    (continuous_const.intervalIntegrable _ _) (γ_cont.intervalIntegrable _ _)
    (fun _ hx => γ_mono (hl.trans hx.1) hx.2)
  have hu := intervalIntegral.integral_mono_on (μ:=volume) hs
    (γ_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun _ hx => γ_mono (hl.trans hq) hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht hu
  rw [m_integral,←intervalIntegral.integral_add_adjacent_intervals
    (γ_cont.intervalIntegrable _ q) (γ_cont.intervalIntegrable _ _)]
  change _ ≤ width z/6.488*(∫ x in p..q, AppendixD.Switch.γ x)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<6.488)]
  have he : width z = right z-q+6.488 := by unfold q p;linarith [length z]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs)
  rw [show q-p=6.488 by unfold q;ring] at hh
  unfold q at *
  unfold p at *
  linarith only [hh,hu]

theorem support {z : ℝ} (hq : 0 ≤ right z) (t : ℝ)
    (ht : exp t * core (right z) ≤ prior (right z)) :
    t-(width (N z)-6.488)/6.488 ≤ L z := by
  have hp : prior (right z) ≤ M z := by
    rw [m_integral]
    unfold prior
    exact intervalIntegral.integral_mono_interval (by linarith [length z,width_bound z])
      (by linarith) le_rfl (.of_forall fun x => (γ_pos x).le) (γ_cont.intervalIntegrable _ _)
  have hs := inclusive (z:=N z) (by rwa [step])
  rw [step] at hs
  have hj : width (N z)/6.488 ≤ exp ((width (N z)-6.488)/6.488) := by
    apply le_trans _ (add_one_le_exp _)
    field_simp
    exact le_of_eq (by ring)
  rw [L,le_log_iff_exp_le (div_pos (m_pos _) (m_pos _)),exp_sub,
    div_le_div_iff₀ (exp_pos _) (m_pos _)]
  have hk := hs.trans (mul_le_mul_of_nonneg_right hj (core_pos _).le)
  linarith only [mul_le_mul_of_nonneg_left hk (exp_pos t).le,
    mul_le_mul_of_nonneg_right (ht.trans hp) (exp_pos ((width (N z)-6.488)/6.488)).le]

#print axioms first
#print axioms support
end AppendixE.End.Ref.Log
