import EFitChart

/-! Explicit nominal successor. The sign selects the positive root
for every real input, including negative reference coordinates. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real End.Ref
set_option maxHeartbeats 2200000

def successor (z : ℝ) :=
  let a := z+R z+2.244-6.8
  let k := 1-1/(21.2:ℝ)^2
  (a+√(k+(a/21.2)^2))/k+6.8

theorem branch_root {t a : ℝ} (h : t-a=√(1+(t/21.2)^2)) :
    let k := 1-1/(21.2:ℝ)^2
    (a+√(k+(a/21.2)^2))/k=t := by
  have h₁ : (t-a)^2=1+(t/21.2)^2 := by rw [h,sq_sqrt (by positivity)]
  have h₂ : t/21.2 ≤ t-a := by
    rw [h]
    exact le_sqrt_of_sq_le (by linarith)
  let k := 1-1/(21.2:ℝ)^2
  have hp : 0 < k := by norm_num [k]
  have hs : 0 ≤ k*t-a := by
    have hp : t / 21.2 / 21.2 ≤ t-a := by
      apply (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 21.2)).trans
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 21.2)]
      linarith only [show 0 ≤ t-a by rw [h];positivity]
    rw [show k*t-a=t-a-t/21.2/21.2 by unfold k;ring]
    exact sub_nonneg.mpr hp
  have he : k+(a/21.2)^2=(k*t-a)^2 := by unfold k;linear_combination -(1-1/(21.2:ℝ)^2)*h₁
  change (a+√(k+(a/21.2)^2))/k=t
  rw [he,sqrt_sq hs,div_eq_iff hp.ne']
  ring

theorem successor_formula (z : ℝ) : successor z=N z := by
  have h : N z-6.8-(z+R z+2.244-6.8)=√(1+((N z-6.8)/21.2)^2) := by
    have hg := gap z
    rw [show R (-(N z)) = 2.244+√(1+((N z-6.8)/21.2)^2) by
      unfold R;congr 3;ring] at hg
    linarith only [hg]
  unfold successor
  exact (congrArg (· + (6.8:ℝ)) (branch_root h)).trans (sub_add_cancel _ _)

theorem centered (z p q : ℝ) (i : ℕ) :
    window z p q i = Series.moments z z (q-z) i-Series.moments z z (p-z) i := by
  simpa only [add_sub_cancel] using state_eq z (p-z) (q-z) i

theorem full_centered (z : ℝ) (i : ℕ) :
    full z i = Series.moments z z (R z) i-Series.moments z z (-R (-z)) i := by
  rw [full,centered,left,right,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub]

#print axioms successor_formula
#print axioms full_centered
end AppendixE.Fit.Compare
