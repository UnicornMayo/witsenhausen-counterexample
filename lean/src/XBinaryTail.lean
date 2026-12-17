import EEndWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Appendix E.4. The negative half-line under a two-point Gaussian weight.
We first compare odds with zero log odds. The weight at zero log odds is
a decreasing even tilt of a Gaussian about the midpoint. -/
noncomputable section
namespace WitsExt.Binary
open MeasureTheory Real Set AppendixA AppendixE.End
set_option maxHeartbeats 1400000

/-- Allow any certified lower bound on the Gaussian CDF at half the spacing. -/
def debit (t L R ν c : ℝ) :=
  ν*exp (ν/2)*(R/2+(exp (R*(t/2+L/t))-c)/R)

def Φ (x : ℝ) : ℝ := ∫ y in Iic x, phi y

theorem survival (x : ℝ) : 1 - Φ x = ∫ y in Ioi x, phi y := by
  have h := integral_add_compl (measurableSet_Iic (a:=x)) Tail.int_phi
  rw [compl_Iic, phi_integral] at h
  unfold Φ
  linarith

/-- A crossing of two unnormalized densities preserves an upper probability bound. -/
theorem transfer {f g : ℝ → ℝ} {s : Set ℝ} {p c : ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hs : MeasurableSet s)
    (hp : p ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hl : ∀ x ∈ s, f x ≤ c * g x) (hr : ∀ x ∈ sᶜ, c * g x ≤ f x)
    (hb : (∫ x in s, g x) ≤ p * ∫ x, g x) :
    (∫ x in s, f x) ≤ p * ∫ x, f x := by
  have h₁ := setIntegral_mono_on hf.integrableOn (hg.const_mul c).integrableOn hs hl
  have h₂ := setIntegral_mono_on (hg.const_mul c).integrableOn hf.integrableOn hs.compl hr
  rw [integral_const_mul] at h₁ h₂
  rw [← integral_add_compl hs hg] at hb
  rw [← integral_add_compl hs hf]
  linarith only [mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left h₂ hp.1]

private theorem paired {f : ℝ → ℝ} (hi : Integrable f volume)
    (he : ∀ x, f (-x) = f x) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Iio (-a) ∪ Ioi a, f x) = 2 * ∫ x in Ioi a, f x := by
  have h : Disjoint (Iio (-a)) (Ioi a) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => (not_lt.mpr (show -a ≤ a by linarith)) (lt_trans hy hx)
  rw [setIntegral_union h measurableSet_Ioi hi.integrableOn hi.integrableOn, two_mul]
  congr 1
  rw [←integral_indicator measurableSet_Iio, ←integral_indicator measurableSet_Ioi,
    ←integral_neg_eq_self ((Iio (-a)).indicator f) volume]
  congr 1
  funext x
  simp only [Set.indicator, mem_Iio, mem_Ioi, neg_lt_neg_iff, he]

private def factor (t x : ℝ) := exp (-(t^2)/8) / (2 * cosh (x*t/2))

private theorem midpoint (t x : ℝ) :
    W t 0 (x+t/2) = factor t x * phi x := by
  rw [Wlogistic, show x+t/2-t=x-t/2 by ring, phi_ratio,
    show (x+t/2)*t-t^2/2-0 = x*t/2+x*t/2 by ring,
    show x*(t/2)-(t/2)^2/2 = -(t^2)/8+x*t/2 by ring,
    exp_add, exp_add, factor, cosh_eq, exp_neg]
  have := exp_pos (x*t/2)
  field_simp
  ring

private theorem factor_mono (t : ℝ) {x y : ℝ} (h : |x| ≤ |y|) :
    factor t y ≤ factor t x := by
  refine div_le_div_of_nonneg_left (exp_pos _).le (by positivity) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [cosh_le_cosh, abs_div, abs_div, abs_mul, abs_mul]
  gcongr

private theorem symmetric_bound {t : ℝ} (ht : 0 < t) :
    (∫ v in Iio 0, W t 0 v) ≤ (1 - Φ (t/2)) * ∫ v, W t 0 v := by
  let a := t/2
  have ha : 0 ≤ a := by unfold a; positivity
  let f := fun x => W t 0 (x+t/2)
  have hi : Integrable f volume := (Wint t 0).comp_add_right (t/2)
  have hf (x : ℝ) : f (-x) = f x := by
    unfold f
    rw [midpoint, midpoint, show phi (-x) = phi x by simp [phi],
      show factor t (-x) = factor t x by simp [factor, neg_mul, neg_div]]
  let s := Iio (-a) ∪ Ioi a
  have hs : MeasurableSet s := measurableSet_Iio.union measurableSet_Ioi
  have hp : (∫ x in s, phi x) ∈ Icc (0:ℝ) 1 :=
    ⟨integral_nonneg (fun x => (phi_pos x).le),
     (setIntegral_le_integral Tail.int_phi (.of_forall fun x => (phi_pos x).le)).trans_eq phi_integral⟩
  have low (x : ℝ) (hx : x ∈ s) : f x ≤ factor t a * phi x := by
    have h : |a| ≤ |x| := by
      rw [abs_of_nonneg ha]
      rcases hx with h|h
      · exact (show a ≤ -x from le_neg.mpr (le_of_lt h)).trans (neg_le_abs x)
      · exact le_trans (le_of_lt h) (le_abs_self x)
    exact (midpoint t x).trans_le (mul_le_mul_of_nonneg_right (factor_mono t h) (phi_pos x).le)
  have high (x : ℝ) (hx : x ∈ sᶜ) : factor t a * phi x ≤ f x := by
    have h : |x| ≤ |a| := by
      rw [abs_of_nonneg ha, abs_le]
      exact ⟨not_lt.mp fun h => hx (Or.inl h), not_lt.mp fun h => hx (Or.inr h)⟩
    exact (mul_le_mul_of_nonneg_right (factor_mono t h) (phi_pos x).le).trans_eq (midpoint t x).symm
  have h := transfer hi Tail.int_phi hs hp (c:=factor t a)
    (by unfold factor; positivity) low high (by rw [phi_integral,mul_one])
  have hneg : (∫ v in Iio 0, W t 0 v) = ∫ x in Ioi a, f x := by
    rw [←integral_indicator measurableSet_Iio, ←integral_indicator measurableSet_Ioi,
      ←integral_sub_left_eq_self ((Iio 0).indicator (W t 0)) volume a]
    congr 1
    funext x
    have hx : W t 0 (a-x) = f x := (congrArg (W t 0) (show a-x = -x+t/2 by unfold a; ring)).trans (hf x)
    simp only [Set.indicator, mem_Iio, mem_Ioi, sub_neg, hx]
  change (∫ x in Iio (-a) ∪ Ioi a, f x) ≤
    (∫ x in Iio (-a) ∪ Ioi a, phi x) * ∫ x, f x at h
  rw [paired hi hf ha, paired Tail.int_phi (fun x => by simp [phi]) ha,
    show (∫ x, f x) = ∫ v, W t 0 v from integral_add_right_eq_self (W t 0) (t/2)] at h
  rw [hneg, survival]
  unfold a at *
  linarith only [h]


private def weightRatio (t L v : ℝ) :=
  (1 + exp (v*t-t^2/2)) / (1 + exp (v*t-t^2/2-L))

private theorem weightRatio_mono {t L : ℝ} (ht : 0 < t) (hl : 0 ≤ L) :
    Monotone (weightRatio t L) := by
  intro x y h
  have he : exp (x*t-t^2/2) ≤ exp (y*t-t^2/2) :=
    exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right h ht.le) le_rfl)
  have hc : exp (-L) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  unfold weightRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    sub_eq_add_neg _ L, exp_add, sub_eq_add_neg _ L, exp_add]
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hc)]

private theorem weighted (t L v : ℝ) :
    W t L v = weightRatio t L v * W t 0 v := by
  rw [Wlogistic, Wlogistic, sub_zero, weightRatio]
  field_simp

/-- The negative tail under the binary weight is no larger than the Gaussian
tail beyond half the spacing, with no lower cutoff on that spacing. -/
theorem W_negative {t L : ℝ} (ht : 0 < t) (hl : 0 ≤ L) :
    (∫ v in Iio 0, W t L v) ≤ (1 - Φ (t/2)) * ∫ v, W t L v := by
  have hp : 1 - Φ (t/2) ∈ Icc (0:ℝ) 1 := by
    rw [survival]
    exact ⟨integral_nonneg (fun x => (phi_pos x).le),
      (setIntegral_le_integral Tail.int_phi (.of_forall fun x => (phi_pos x).le)).trans_eq phi_integral⟩
  refine transfer (Wint t L) (Wint t 0) measurableSet_Iio hp (c := weightRatio t L 0)
    (by unfold weightRatio; positivity) ?_ ?_ (symmetric_bound ht)
  · exact fun x hx => (weighted t L x).trans_le
      (mul_le_mul_of_nonneg_right (weightRatio_mono ht hl (le_of_lt hx)) (Wpos t 0 x).le)
  · exact fun x hx => (mul_le_mul_of_nonneg_right
      (weightRatio_mono ht hl (not_lt.mp hx)) (Wpos t 0 x).le).trans_eq (weighted t L x).symm

#print axioms W_negative
end WitsExt.Binary
