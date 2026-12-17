import AFinishExp
import ESpaceHazard

/-! Uniform scalar bound for the initial-state side. Use the tangent
lower bound for the quadratic exponent at the upper endpoint. Then
the required product is separately convex in both coordinates. -/
noncomputable section
namespace AppendixE.Space
open Real Set AppendixA.Finish
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

def C (q h : ℝ) := 2.319+2.46-h-0.07*q
def exponent (q h : ℝ) := (h+2.16)*H (q+(h+2.16)/2)/25
def tang (q h : ℝ) := exponent q h - 0.93*(3.61-h)^2/50
def U (q : ℝ) := 0.09276 + 0.0028*max (q-14.79) 0
def claim (a c : ℝ) := (c+10.25)*exp (-a) ≤ c

theorem claim.mix {a b c d t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hab : a ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (h₁ : claim a c) (h₂ : claim b d) :
    claim ((1-t)*a+t*b) ((1-t)*c+t*d) := by
  unfold claim at *
  have h := chord ht ht' (le_refl (exp (-a))) (le_refl (exp (-b)))
  have hc := hd.trans hcd
  have hu := sub_nonneg.mpr ht'
  rw [show -((1-t)*a+t*b)=(1-t)*(-a)+t*(-b) by ring]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hh := exp_le_exp.mpr (neg_le_neg hab)
  linarith only [mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ ht,
    mul_nonneg (mul_nonneg ht hu) (mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr hh))]

private theorem corner₁ : claim (tang 9.70 1.90) (C 9.70 1.90) := by
  unfold claim
  refine (mul_le_mul_of_nonneg_left (show exp (-(tang 9.70 1.90)) ≤ 0.13 from ?_)
    (by norm_num [C])).trans (by norm_num [C])
  apply exp_upper <;> norm_num [trial,tang,exponent,H]
private theorem corner₂ : claim (tang 9.70 3.61) (C 9.70 3.61) := by
  unfold claim
  refine (mul_le_mul_of_nonneg_left (show exp (-(tang 9.70 3.61)) ≤ 0.04 from ?_)
    (by norm_num [C])).trans (by norm_num [C])
  apply exp_upper <;> norm_num [trial,tang,exponent,H]
private theorem corner₃ : claim (tang 14.79 1.90) (C 14.79 1.90) := by
  unfold claim
  refine (mul_le_mul_of_nonneg_left (show exp (-(tang 14.79 1.90)) ≤ 0.06 from ?_)
    (by norm_num [C])).trans (by norm_num [C])
  apply exp_upper <;> norm_num [trial,tang,exponent,H]
private theorem corner₄ : claim (tang 14.79 3.61) (C 14.79 3.61) := by
  unfold claim
  refine (mul_le_mul_of_nonneg_left (show exp (-(tang 14.79 3.61)) ≤ 0.0128 from ?_)
    (by norm_num [C])).trans (by norm_num [C])
  apply exp_upper <;> norm_num [trial,tang,exponent,H]

private theorem edge {q h : ℝ} (hq : q ∈ Icc 9.70 14.79) (hh : h ∈ Icc 1.90 3.61)
    (a : claim (tang q 1.90) (C q 1.90)) (b : claim (tang q 3.61) (C q 3.61)) :
    claim (tang q h) (C q h) := by
  let t := (h-1.90)/(3.61-1.90)
  have hi := claim.mix (t:=t)
    (div_nonneg (sub_nonneg.mpr hh.1) (by norm_num))
    ((div_le_one (by norm_num : 0 < (3.61:ℝ)-1.90)).mpr (by linarith [hh.2]))
    (by unfold tang exponent H; linarith [hq.1]) (by unfold C; linarith)
    (by unfold C; linarith [hq.2]) a b
  convert hi using 1 <;> unfold t <;> first | unfold C; ring | unfold tang exponent H; ring

theorem rectangle {q h : ℝ} (hq : q ∈ Icc 9.70 14.79) (hh : h ∈ Icc 1.90 3.61) :
    claim (tang q h) (C q h) := by
  let t := (q-9.70)/(14.79-9.70)
  have a := edge (by norm_num [mem_Icc]) hh corner₁ corner₂
  have b := edge (by norm_num [mem_Icc]) hh corner₃ corner₄
  have hi := claim.mix (t:=t)
    (div_nonneg (sub_nonneg.mpr hq.1) (by norm_num))
    ((div_le_one (by norm_num : 0 < (14.79:ℝ)-9.70)).mpr (by linarith [hq.2]))
    (by unfold tang exponent H; linarith [hh.1]) (by unfold C; linarith)
    (by unfold C; linarith [hh.2]) a b
  convert hi using 1 <;> unfold t <;> first | unfold C; ring | unfold tang exponent H; ring

theorem upper_scalar {q h : ℝ} (hq : 9.70 ≤ q) (hh : h ∈ Icc 1.90 3.61) :
    0 < 25*U q ∧ 0 ≤ 25*U q-(h+0.07*q-2.46) ∧
    10.25 ≤ (25*U q-(h+0.07*q-2.46))*(exp (exponent q h)-1) := by
  let a := min q 14.79
  have ha : a ∈ Icc (9.70:ℝ) 14.79 :=
    ⟨le_min hq (by norm_num),min_le_right _ _⟩
  have he : 25*U q-(h+0.07*q-2.46)=C a h := by
    unfold U C a; rcases le_total q 14.79 with hx|hx
    · rw [min_eq_left hx,max_eq_right (sub_nonpos.mpr hx)]; ring
    rw [min_eq_right hx,max_eq_left (sub_nonneg.mpr hx)]; ring
  have hc : 0 ≤ C a h := by unfold C; linarith [ha.2,hh.2]
  rw [he]
  refine ⟨by unfold U; have := le_max_right (q-14.79) 0; positivity,hc,?_⟩
  have hi := rectangle ha hh
  have ht : tang a h ≤ exponent q h := by
    unfold tang exponent H
    linarith only [sq_nonneg (3.61-h),mul_nonneg (sub_nonneg.mpr (show a ≤ q from min_le_left _ _))
      (by linarith [hh.1] : 0 ≤ h+2.16)]
  have hb := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht))
    (show 0 ≤ C a h+10.25 by positivity)).trans hi
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hb
  linarith

#print axioms upper_scalar
end AppendixE.Space
