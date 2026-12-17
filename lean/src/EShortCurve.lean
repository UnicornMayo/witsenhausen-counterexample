import EDelta
import EGamma

/-! Short spacings. Interpolate a lower bound for the displacement
in squared midpoint coordinates, using four one-dimensional arcs. -/
noncomputable section
namespace AppendixE.Short
open Real Set Ref MeasureTheory AppendixD AppendixD.Force NormalTail
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def surv (x : ℝ) := Bayes.source.real (Ici x)

theorem surv_Q (x : ℝ) : surv (5*x) = Q x := by
  rw [← Force.mass x]
  simp only [surv, right, measureReal_def,Measure.restrict_apply_univ]

theorem surv_anti : Antitone surv := by
  intro x y h
  exact measureReal_mono (Ici_subset_Ici.mpr h)

theorem surv_le (x : ℝ) : surv x ≤ 1 := measureReal_le_one

private theorem Q_upper {x v : ℝ} (hx : 0 < x) (hv : 0 ≤ v)
    (h : (x^2+2)*0.399 ≤ (x*(x^2+3)*v)*AppendixB.Trial.P (-(x^2/2))^8) :
    surv (5*x) ≤ v := by
  have hc : NormalTail.c ≤ 0.399 := by
    unfold NormalTail.c
    rw [div_le_iff₀ (by positivity)]
    have hh : 2.5063 ≤ √(π/(1/2)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [pi_gt_d4]
    linarith
  have ha : 0 ≤ AppendixB.Trial.P (-(x^2/2)) := by
    unfold AppendixB.Trial.P
    rw [neg_neg]; positivity
  have he := AppendixB.Trial.exp_lower ha
  rw [neg_neg] at he
  rw [surv_Q]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x*(x^2+3))
  apply (two_mills hx).2.trans
  unfold NormalTail.φ
  rw [show -(1/2:ℝ)*x^2= -(x^2/2) by ring,exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ x^2+2)).trans
    (h.trans (mul_le_mul_of_nonneg_left he (by positivity)))

theorem surv_1 : surv 5.4 ≤ 0.157 := by
  rw [show (5.4:ℝ) = 5*1.08 by norm_num]
  apply Q_upper <;> norm_num [AppendixB.Trial.P]
theorem surv_2 : surv 7.3 ≤ 0.076 := by
  rw [show (7.3:ℝ) = 5*1.46 by norm_num]
  apply Q_upper <;> norm_num [AppendixB.Trial.P]
theorem surv_3 : surv 7.55 ≤ 0.0686 := by
  rw [show (7.55:ℝ) = 5*1.51 by norm_num]
  apply Q_upper <;> norm_num [AppendixB.Trial.P]

def B (t : ℝ) := 2 * f ((t+0.056)*5/106)-1.912

private theorem sq_combo {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  linear_combination h + (a*x^2+b*y^2)*hab

private theorem chord {x y t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) (hg : a*x^2+b*y^2 = t^2) :
    a*B x+b*B y ≤ B t := by
  have hm : a*x+b*y ≤ t := by
    nlinarith only [sq_combo (x:=x) (y:=y) ha hb he,hg,ht]
  have h₁ := fsq ((x+0.056)*5/106)
  have h₂ := fsq ((y+0.056)*5/106)
  have h₃ := fsq ((t+0.056)*5/106)
  have h₄ := sq_combo (x:=f ((x+0.056)*5/106)) (y:=f ((y+0.056)*5/106)) ha hb he
  rw [h₁,h₂] at h₄
  have hsq : (a*f ((x+0.056)*5/106)+b*f ((y+0.056)*5/106))^2 ≤ f ((t+0.056)*5/106)^2 := by
    linarith only [h₄,h₃,he,hg,hm]
  have hu : a*f ((x+0.056)*5/106)+b*f ((y+0.056)*5/106) ≤ f ((t+0.056)*5/106) := by
    nlinarith only [hsq,fpos ((t+0.056)*5/106)]
  unfold B
  linarith only [he,hu]

theorem interpolate {x y k t : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (ht : t ∈ Icc x y) (hk : 0 ≤ k)
    (hl : k*exp (x^2/100) ≤ B x) (hr : k*exp (y^2/100) ≤ B y) :
    k*exp (t^2/100) ≤ B t := by
  have hp : 0 ≤ t := hx.trans ht.1
  have hd : 0 < y^2-x^2 := by nlinarith
  let a := (y^2-t^2)/(y^2-x^2)
  let b := (t^2-x^2)/(y^2-x^2)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp ht.2 2)) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx ht.1 2)) hd.le
  have he : a+b=1 := by unfold a b; field_simp; ring
  have hg : a*x^2+b*y^2=t^2 := by unfold a b; field_simp; ring
  have hv := convexOn_exp.2 (mem_univ (x^2/100)) (mem_univ (y^2/100)) ha hb he
  simp only [smul_eq_mul] at hv
  rw [show a*(x^2/100)+b*(y^2/100)=t^2/100 by linarith only [hg]] at hv
  linarith only [mul_le_mul_of_nonneg_left hv hk,mul_le_mul_of_nonneg_left hl ha,
    mul_le_mul_of_nonneg_left hr hb,chord hp ha hb he hg]

private theorem value {t k m : ℝ} (hm : 0 ≤ m) (hs : ((m+1.912)/2)^2 ≤ 1+((t+0.056)*5/106)^2)
    (hp : 0 ≤ AppendixB.Trial.P (t^2/200))
    (hh : k ≤ m*(AppendixB.Trial.P (t^2/200)^8)^2) : k*exp (t^2/100) ≤ B t := by
  have hb : m ≤ B t := by
    have h := (Real.le_sqrt (by linarith : 0 ≤ (m+1.912)/2) (by positivity)).mpr hs
    unfold B f
    linarith only [h]
  rw [← le_div_iff₀ (by positivity),div_eq_mul_inv,← exp_neg,
    show -(t^2/100) = -(t^2/200) + -(t^2/200) by ring,exp_add,← sq]
  exact hh.trans (mul_le_mul hb (pow_le_pow_left₀ (by positivity)
    (AppendixB.Trial.exp_lower hp) 2) (by positivity) (hm.trans hb))

theorem knot₀ : 0.079 * exp (3.2^2/100) ≤ B 3.2 := by
  apply value (m:=0.11144) <;> norm_num [AppendixB.Trial.P]
theorem knot₁ : 0.079 * exp (13^2/100) ≤ B 13 := by
  apply value (m:=0.43684) <;> norm_num [AppendixB.Trial.P]
theorem knot₂ : 0.0575 * exp (14.9^2/100) ≤ B 14.9 := by
  apply value (m:=0.53559) <;> norm_num [AppendixB.Trial.P]
theorem knot₃ : 0.05515 * exp (15.15^2/100) ≤ B 15.15 := by
  apply value (m:=0.54926) <;> norm_num [AppendixB.Trial.P]
theorem knot₄ : 0.05475 * exp (15.2^2/100) ≤ B 15.2 := by
  apply value (m:=0.55202) <;> norm_num [AppendixB.Trial.P]

#print axioms interpolate
#print axioms knot₄
end AppendixE.Short
