import EEndAlphaLower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Two endpoint inequalities certify a whole spacing and log odds
rectangle. The price support is concave in the reversed log odds. -/
noncomputable section
namespace AppendixE.End.Heat.Support
open MeasureTheory Real Set AppendixA
set_option maxHeartbeats 1900000

def poly (a u : ℝ) :=
  0.95*(a^3-3*a) - 0.085*a^2*u - 0.1175*a*(u^2+10.2)

theorem const_lower : 0.626 ≤ π/2*phi 0 := by
  have hh : √(2*π) ≤ 2.507 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d4]⟩
  unfold phi
  rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,←mul_div_assoc,
    le_div_iff₀ (by positivity)]
  linarith only [hh,pi_gt_d4]

theorem poly_le {a u : ℝ} (ha : 3.24 ≤ a) :
    π * poly a u ≤ π*Q a (-u/(2*a))-0.47*a*8 := by
  have he : Q a (-u/(2*a)) = poly a u+0.1175*a*10.2 := by
    have hp : 0 < a := by linarith
    unfold Q poly
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le (show 0 ≤ a by linarith),ha]

theorem poly_mono {a b u : ℝ} (ha : 3.24 ≤ a) (hab : a ≤ b) (hb : b < 3.72)
    (hl : -7 ≤ u) (hu : u ≤ 7) : poly a u ≤ poly b u := by
  have h₁ : u^2 ≤ 49 := by nlinarith
  have h₂ : 0 ≤ 0.95*(b^2+a*b+a^2-3)-0.085*(a+b)*u-0.1175*(u^2+10.2) := by
    have hs : (a+b)*u ≤ 7.44*7 := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ a+b by linarith) |>.trans (by linarith)
    nlinarith only [hs,h₁,ha,hab,sq_nonneg (a-3.24),sq_nonneg (b-3.24),
      mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ b-3.24 by linarith)]
  unfold poly
  linarith only [mul_nonneg h₂ (sub_nonneg.mpr hab)]

def Test (a b p u : ℝ) := p*exp ((b^2-u)/2) ≤ 0.626*poly a u

theorem convex_test {a b p u v x : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hu : Test a b p u) (hv : Test a b p v) (hx : x ∈ Icc u v) : Test a b p x := by
  rcases hx.1.eq_or_lt with he|hl
  · rwa [←he]
  rcases hx.2.eq_or_lt with he|hh
  · rwa [he]
  let m := (v-x)/(v-u)
  let n := (x-u)/(v-u)
  have hm : 0 ≤ m := div_nonneg (by linarith) (by linarith)
  have hn : 0 ≤ n := div_nonneg (by linarith) (by linarith)
  have hd : v-u ≠ 0 := by linarith
  have hs : m+n=1 := by unfold m n;field_simp;ring
  have ht : m*u+n*v=x := by unfold m n;field_simp;ring
  have he := convexOn_exp.2 (mem_univ ((b^2-u)/2)) (mem_univ ((b^2-v)/2)) hm hn hs
  simp only [smul_eq_mul] at he
  rw [show m*((b^2-u)/2)+n*((b^2-v)/2) = (b^2-x)/2 by
    linarith only [congrArg (fun y => y*b^2) hs,ht]] at he
  have hq : m*poly a u+n*poly a v ≤ poly a x := by
    have hk : x^2 ≤ m*u^2+n*v^2 := by
      linarith only [congrArg (fun y => y*x^2) hs,congrArg (fun y => y*x) ht,
        mul_nonneg hm (sq_nonneg (u-x)),mul_nonneg hn (sq_nonneg (v-x))]
    unfold poly
    linarith only [congrArg (fun y => y*(0.95*(a^3-3*a)-0.1175*a*10.2)) hs,
      congrArg (fun y => y*a^2) ht,mul_le_mul_of_nonneg_left hk ha]
  unfold Test at *
  linarith only [mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hu hm,
    mul_le_mul_of_nonneg_left hv hn,hq]

theorem certified {d L a b p u v : ℝ} (ha : 3.24 ≤ a) (hb : b < 3.72)
    (hu : -7 ≤ u) (hv : v ≤ 7) (hp : 0 ≤ p)
    (hd : d ∈ Icc (2*a) (2*b)) (hl : -L ∈ Icc u v)
    (h₁ : Test a b p u) (h₂ : Test a b p v) : p ≤ alpha d L := by
  let x := d/2
  have hx : a ≤ x := by unfold x;linarith [hd.1]
  have hy : x ≤ b := by unfold x;linarith [hd.2]
  have hz : 0 < x := by linarith
  have ht := convex_test (by linarith) hp h₁ h₂ hl
  have hs := poly_mono ha hx (hy.trans_lt hb) (hu.trans hl.1) (hl.2.trans hv)
  have hr : 2*x*(L/(2*x)) = L := by rw [mul_div_cancel₀ _ (by positivity)]
  have hh := integrated (ha.trans hx) (hy.trans_lt hb) hr
  have hk := poly_le (u:=-L) (ha.trans hx)
  rw [neg_neg] at hk
  rw [show 2*x=d by unfold x;ring] at hh hk
  apply le_trans _ hh
  unfold Test at ht
  have he : (x^2+L)/2 ≤ (b^2- -L)/2 := by linarith only [pow_le_pow_left₀ hz.le hy 2]
  have h₃ : p*exp ((x^2+L)/2) ≤ 0.626*poly x (-L) :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hp).trans (ht.trans
      (mul_le_mul_of_nonneg_left hs (by norm_num)))
  have h₄ : 0 ≤ poly x (-L) := by
    linarith only [h₃,mul_nonneg hp (exp_pos ((x^2+L)/2)).le]
  have ht' := mul_le_mul_of_nonneg_right const_lower h₄
  unfold scale
  rw [show -(2*x)^2/8-L/2 = -((x^2+L)/2) by unfold x;ring,exp_neg]
  have hw := phi_pos 0
  field_simp
  linarith only [h₃,ht',mul_le_mul_of_nonneg_left hk hw.le]

#print axioms certified
end AppendixE.End.Heat.Support
