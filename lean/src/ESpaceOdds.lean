import ESpaceSplit
import ESpaceLogistic

/-! From log-density enclosures to a global pointwise overlap bound.
The favorable density is selected by the sign of the displacement in
the log-odds coordinate. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory AppendixA AppendixD Bayes Force
set_option maxHeartbeats 2400000

structure Band (p A x u : ℝ) : Prop where
  low : log A+x-(u^2+0.011)/2 ≤ log p
  high : log p ≤ log A+x+log 1.09

structure Channel (S : ℝ → ℝ) (q d L c A : ℝ) : Prop where
  positive : 0 < q
  scale : 0 < A
  range : 4.90 ≤ d ∧ d ≤ 6.40
  mass : 0 ≤ L ∧ L ≤ 6
  earlier : ∀ y, Band (den (left q) S y) A ((L-d*(y-c))/2) (y-c)
  later : ∀ y, Band (den (right q) S y) A ((d*(y-c)-L)/2) (y-c)
  distance : ∀ y, d-0.75 ≤ gap S q y
  tight : ∀ y, |y-c| < d/2 → |y-c|+d/2 < 5 → d-0.19 ≤ gap S q y

variable {S g : ℝ → ℝ} {q d L c A : ℝ}

def root (S : ℝ → ℝ) (q y : ℝ) :=
  exp ((log (den (right q) S y) + log (den (left q) S y))/2)

theorem overlap_K (hs : Measurable S) (hq : 0 < q) (y : ℝ) :
    overlap S q y = root S q y * K (odds S q y) ∧
    den (left q) S y * den (right q) S y / (den (left q) S y+den (right q) S y)^2 =
      K (odds S q y)^2 := by
  have hp := Overlap.pos (left_pos q) hs y
  have hn := Overlap.pos (tail_pos hq) hs y
  have hh : exp (-(odds S q y)/2)^2 = den (left q) S y/den (right q) S y := by
    rw [sq,←exp_add,odds,show -(log (den (right q) S y)-log (den (left q) S y))/2+
      -(log (den (right q) S y)-log (den (left q) S y))/2 =
      log (den (left q) S y)-log (den (right q) S y) by ring,
      exp_sub,exp_log hp,exp_log hn]
  have hr : root S q y * exp (-(odds S q y)/2) = den (left q) S y := by
    rw [root,←exp_add,odds,show (log (den (right q) S y) + log (den (left q) S y))/2+
      -(log (den (right q) S y)-log (den (left q) S y))/2 =
      log (den (left q) S y) by ring,exp_log hp]
  rw [overlap,K,hh,←mul_div_assoc,hr,div_pow,hh]
  constructor <;> field_simp <;> ring

namespace Channel
variable (h : Channel S q d L c A)
include h

theorem high (y : ℝ) : root S q y ≤ A*1.09 := by
  rw [root,←Real.le_log_iff_exp_le (mul_pos h.scale (by norm_num))]
  rw [log_mul h.scale.ne' (by norm_num)]
  linarith only [(h.earlier y).high,(h.later y).high]

theorem start : |odds S q c+L| ≤ 0.10 := by
  have ha : log 1.09 ≤ 0.09 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (1.09:ℝ))]
  obtain ⟨hl,hu⟩ := h.earlier c
  obtain ⟨hv,hw⟩ := h.later c
  rw [abs_le,odds]
  constructor <;> linarith only [ha,hl,hu,hv,hw]

theorem growth (hs : Measurable S) {x y : ℝ} (hxy : x ≤ y) :
    (d-0.75)*(y-x) ≤ odds S q y - odds S q x := by
  apply mul_sub_le_image_sub_of_le_deriv
    (fun z => (odds_diff hs h.positive z).differentiableAt) _ hxy
  intro z
  rw [(odds_diff hs h.positive z).deriv]
  exact h.distance z

theorem mono (hs : Measurable S) : Monotone (odds S q) :=
  fun _ _ hxy => sub_nonneg.mp ((mul_nonneg (by linarith [h.range.1] : 0 ≤ d-0.75)
    (sub_nonneg.mpr hxy)).trans (h.growth hs hxy))

theorem onto (hs : Measurable S) : Function.Surjective (odds S q) := by
  intro t
  let a := |t - odds S q 0|
  have hp : 0 ≤ a := abs_nonneg _
  have hm := mul_le_mul_of_nonneg_right (by linarith [h.range.1] : 1 ≤ d-0.75) hp
  have h₁ := h.growth hs (neg_nonpos.mpr hp)
  have h₂ := h.growth hs hp
  have hh : Continuous (odds S q) := continuous_iff_continuousAt.mpr
    fun y => (odds_diff hs h.positive y).continuousAt
  have he : -a ≤ t - odds S q 0 ∧ t - odds S q 0 ≤ a := abs_le.mp le_rfl
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (by linarith : -a ≤ a)
    hh.continuousOn (show t ∈ Icc (odds S q (-a)) (odds S q a) from
      ⟨by linarith,by linarith⟩)
  exact ⟨y,hy⟩

theorem near (hs : Measurable S) {y : ℝ} (ht : |odds S q y| ≤ 4) :
    |y-c| < d/2 ∧ |y-c|+d/2 < 5 := by
  obtain ⟨ha,hb⟩ := abs_le.mp h.start
  have hr := h.mass
  have hh : (d-0.75)*|y-c| ≤ 10.10 := by
    rcases le_total c y with hc|hc
    · rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      linarith only [h.growth hs hc,(abs_le.mp ht).2,ha,hr.2]
    rw [abs_of_nonpos (sub_nonpos.mpr hc)]
    linarith only [h.growth hs hc,(abs_le.mp ht).1,hb,hr.1]
  have hd := h.range
  have hp : 0 < d-0.75 := by linarith
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hh,hd.1,sq_nonneg (d-4.90)]
  rw [←lt_sub_iff_add_lt]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh,hd.2,mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]

theorem low (hs : Measurable S) {y : ℝ} (ht : |odds S q y| ≤ 4) :
    A*exp (-(0.011/2)-L^2/(2*d^2))*
      (1-((odds S q y)^2+2*L*odds S q y)/(2*d^2)) ≤ root S q y := by
  let t := odds S q y
  let v := (t+L)/d
  let u := y-c
  have hd : 0 < d := by linarith [h.range.1]
  have hv : d*v=t+L := mul_div_cancel₀ _ hd.ne'
  have hu : |u| < d/2 := (h.near hs ht).1
  have hh : |v| < d/2 := by
    unfold v t
    rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    linarith only [ht,h.mass.1,h.mass.2,abs_add_le (odds S q y) L,
      abs_of_nonneg h.mass.1,pow_le_pow_left₀ (by norm_num) h.range.1 2]
  have he : u^2-v^2 ≤ |d*(u-v)| := by
    rw [abs_mul,abs_of_pos hd,mul_comm d]
    have hu' := abs_add_le u v
    linarith only [le_abs_self ((u-v)*(u+v)),abs_mul (u-v) (u+v),
      mul_le_mul_of_nonneg_left (show |u+v| ≤ d by linarith) (abs_nonneg (u-v))]
  have hj : log A-(v^2+0.011)/2 ≤
      (log (den (right q) S y) + log (den (left q) S y))/2 := by
    rw [mul_sub,hv] at he
    unfold u t odds at he
    rcases le_total 0 (d*(y-c)-(log (den (right q) S y)-log (den (left q) S y)+L)) with he'|he'
    · rw [abs_of_nonneg he'] at he
      linarith only [he,(h.later y).low]
    rw [abs_of_nonpos he'] at he
    linarith only [he,(h.earlier y).low]
  apply le_trans _ (exp_le_exp.mpr hj)
  rw [exp_sub (log A),exp_log h.scale]
  let X := -(t^2+2*L*t)/(2*d^2)
  have he' : -(0.011/2)-L^2/(2*d^2)+X = -((v^2+0.011)/2) := by
    unfold X v; field_simp; ring
  rw [div_eq_mul_inv A,←exp_neg,←he',exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by apply le_trans _ (add_one_le_exp X); unfold X t; exact le_of_eq (by ring))
    (exp_pos _).le) h.scale.le
end Channel
end AppendixE.Space
