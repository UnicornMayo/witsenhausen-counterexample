import AFreeMoments

/-! A Gaussian trial estimate for the free translation loss. -/
noncomputable section
namespace AppendixA
open MeasureTheory Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Free
def p (t : ℝ) := 1+t^2
def r (t : ℝ) := 1-t^2/2

def X (t y : ℝ) :=
  quartic (p t ^2) (-2*r t*p t*t) (-2*p t*t^2) (r t*t^3) (t^4) y * phi (y-0)
def Y (t y : ℝ) :=
  quartic (-2*p t^2) ((2*r t*p t+2*p t)*t) ((2*p t-r t)*t^2) (-2*t^3) 0 y * phi (y-t)
def Z (t y : ℝ) :=
  quartic (p t ^2) (-2*p t*t) (t^2) 0 0 y * phi (y-2*t)
def major (t y : ℝ) := X t y + Y t y + exp (t^2)*Z t y

theorem major_eval (t : ℝ) :
    Integrable (major t) volume ∧
    (∫ y, major t y) = t^2*p t*r t + ((1-t^2+(t^2)^2)*exp (t^2)-1) := by
  have hx := shifted (p t ^2) (-2*r t*p t*t) (-2*p t*t^2) (r t*t^3) (t^4) 0
  have hy := shifted (-2*p t^2) ((2*r t*p t+2*p t)*t) ((2*p t-r t)*t^2) (-2*t^3) 0 t
  have hz := shifted (p t ^2) (-2*p t*t) (t^2) 0 0 (2*t)
  have hi : Integrable (fun y => X t y+Y t y) volume := hx.1.add hy.1
  refine ⟨hi.add (hz.1.const_mul _), ?_⟩
  unfold major
  rw [integral_add hi ((show Integrable (Z t) volume from hz.1).const_mul _),integral_const_mul]
  unfold X Y Z
  rw [integral_add hx.1 hy.1,hx.2,hy.2,hz.2]
  unfold eval quartic r p
  ring

theorem shift1 (t y : ℝ) : phi (y-t) = exp (t*y-t^2/2)*phi y := by
  unfold phi
  rw [← mul_div_assoc,← exp_add]
  congr 2
  ring

theorem shift2 (t y : ℝ) : exp (t^2)*phi (y-2*t) = exp (t*y-t^2/2)^2*phi y := by
  unfold phi
  rw [← mul_div_assoc,← mul_div_assoc,← exp_add,pow_two (exp _),← exp_add,← exp_add]
  congr 2
  ring

theorem major_identity (t y : ℝ) :
    major t y =
    (r t*(2*p t*U t y*(t*y)-baseD t y*(t*y)^2)+(p t*U t y-baseD t y*(t*y))^2)*phi y := by
  unfold major X Y Z quartic
  rw [sub_zero,shift1,mul_left_comm (exp (t^2)) _ (phi (y-2*t)),shift2]
  unfold U baseD
  ring

theorem trial {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) (p u w : ℝ) :
    p^2*r*(u^2/d) ≤ r*(2*p*u*w-d*w^2)+(p*u-d*w)^2 := by
  have hp := hr.trans_le hd
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (p*u-d*w))]

theorem floor_pos {t : ℝ} (ht : t^2 < 2) (y : ℝ) :
    0 < r t ∧ r t ≤ baseD t y := by
  unfold r baseD
  constructor
  · nlinarith
  · linarith [add_one_le_exp (t*y-t^2/2)]

theorem density (t y : ℝ) (ht : t^2 < 2) :
    0 ≤ (U t y)^2/baseD t y*phi y ∧
    p t^2*r t * ((U t y)^2/baseD t y*phi y) ≤ major t y := by
  obtain ⟨hr,hd⟩ := floor_pos ht y
  have he : 0 < phi y := by unfold phi; positivity
  have hp := hr.trans_le hd
  refine ⟨by positivity,?_⟩
  rw [major_identity,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (trial hr hd _ _ _) he.le

theorem numeric {T : ℝ} (hl : 0 ≤ T) (hu : T ≤ 0.212) :
    T*(1+T)*(1-T/2) + ((1-T+T^2)*exp T-1) ≤
      (1+T)^2*(1-T/2)*(T*(1-0.32*T)) := by
  have h := exp_bound' hl (by linarith) (n:=4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hp : 0 ≤ 1-T+T^2 := by nlinarith
  have h2 := pow_le_pow_left₀ hl hu 2
  have h4 := pow_le_pow_left₀ hl hu 4
  have hq : 0 ≤ (9/50:ℝ) - 97/150*T-85/96*T^2+109/2400*T^3-5/96*T^4 := by
    linarith [pow_nonneg hl 3]
  linarith only [mul_nonneg (sq_nonneg T) hq,mul_le_mul_of_nonneg_left h hp]

end Free

open Free

theorem free_integrable_sq {t : ℝ} (ht : t^2 < 2) :
    Integrable (fun y : ℝ => (U t y)^2 / baseD t y * phi y) volume := by
  have hr := (floor_pos ht 0).1
  have hp : 0 < p t := by unfold p; positivity
  refine ((major_eval t).1.div_const (p t^2*r t)).mono' ?_ (.of_forall fun y => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold U baseD phi
    fun_prop
  · rw [norm_eq_abs,abs_of_nonneg (density t y ht).1]
    exact (le_div_iff₀' (by positivity)).mpr (density t y ht).2

theorem free_bound_sq {t : ℝ} (hu : t^2 ≤ 0.212) : free t ≤ t^2*(1-0.32*t^2) := by
  have ht : t^2 < 2 := by linarith
  have hr := (floor_pos ht 0).1
  have hp : 0 < p t := by unfold p; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < p t^2*r t)
  unfold free
  rw [← integral_const_mul]
  apply (integral_mono ((free_integrable_sq ht).const_mul _) (major_eval t).1
    (fun y => (density t y ht).2)).trans
  rw [(major_eval t).2]
  exact numeric (sq_nonneg _) hu

theorem free_integrable {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) :
    Integrable (fun y : ℝ => (U t y)^2 / baseD t y * phi y) volume :=
  free_integrable_sq (by nlinarith)

theorem free_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) : free t ≤ t^2*(1-0.32*t^2) :=
  free_bound_sq (by nlinarith)

#print axioms free_integrable_sq
#print axioms free_bound_sq

#print axioms free_integrable
#print axioms free_bound
end AppendixA
