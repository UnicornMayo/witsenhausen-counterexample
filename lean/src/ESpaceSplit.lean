import ESpaceFubini
import DIntervene

/-! Split the true observation law at the switch. The derivative of log odds
and the between-group conditional variance are calculated without densities
for the sender actions. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixD Bayes Force Overlap Real Set MeasureTheory Filter
set_option maxHeartbeats 2500000
variable {S g : ℝ → ℝ} {s x z q : ℝ}

def odds (S : ℝ → ℝ) (q y : ℝ) := log (den (right q) S y) - log (den (left q) S y)
def gap (S : ℝ → ℝ) (q y : ℝ) := mean (right q) S y - mean (left q) S y
def overlap (S : ℝ → ℝ) (q y : ℝ) :=
  den (left q) S y * den (right q) S y / (den (left q) S y + den (right q) S y)

theorem tail_pos (hq : 0 < q) : 0 < right q univ := by
  simpa only [show 5*(q/5) = q by ring] using Force.right_pos (x:=q/5) (by positivity)

theorem odds_diff (hs : Measurable S) (hq : 0 < q) (y : ℝ) :
    HasDerivAt (odds S q) (gap S q y) y := by
  have hp := pos (left_pos q) hs y
  have hn := pos (tail_pos hq) hs y
  have hd := ((score (tail_pos hq) hs y).log hn.ne').sub ((score (left_pos q) hs y).log hp.ne')
  exact hd.congr_deriv (by unfold gap; field_simp; ring)

theorem split_den (hs : Measurable S) (q y : ℝ) :
    den source S y = den (left q) S y + den (right q) S y := by
  unfold den
  conv_lhs => rw [←cut q,integral_add_measure (lk_int hs _) (lk_int hs _)]

theorem split_mean (h : Response S g) (hq : 0 < q) (y : ℝ) :
    g y = pooled (left q) (right q) S S y := by
  rw [h.fit.mean,posterior_integral h.fit.measurable,split_den h.fit.measurable q,
    pooled,mul_comm (den _ _ _) (mean _ _ _),mean_mul (left_pos q) h.fit.measurable,
    mul_comm (den _ _ _) (mean _ _ _),mean_mul (tail_pos hq) h.fit.measurable]
  simp_rw [mul_comm (lk S y _)]
  rw [←integral_add_measure (first_int h.fit.measurable y) (first_int h.fit.measurable y),cut]

theorem point_variance (h : Response S g) (hq : 0 < q) (y : ℝ) :
    (gap S q y)^2 * (den (left q) S y * den (right q) S y) /
      (den (left q) S y+den (right q) S y)^2 ≤ variance source S g y := by
  have hs := h.fit.measurable
  have hp := pos (left_pos q) hs y
  have hn := pos (tail_pos hq) hs y
  have hi : Integrable (fun x => square S g (x,y)) source := by
    have he := shifted_int (ν:=source) hs y
    have hm := (score_aux (μ:=source) hs y).1.const_mul (2*(y-g y))
    apply ((he.add hm).add ((lk_int hs y).const_mul ((y-g y)^2))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply,square]; ring
  have hv : variance source S g y =
      (loss (left q) S g y + loss (right q) S g y)/(den (left q) S y+den (right q) S y) := by
    rw [variance,posterior_integral hs,split_den hs q]
    congr 1
    unfold Overlap.loss
    rw [←integral_add_measure hi.restrict hi.restrict,cut]
    exact integral_congr_ae (Eventually.of_forall fun x => by unfold square; ring)
  have hl := (change_estimator (left_pos q) hs hi.restrict (mean (left q) S)).2
  have hr := (change_estimator (tail_pos hq) hs hi.restrict (mean (right q) S)).2
  have h₀ : (g y - mean (left q) S y)^2*den (left q) S y +
      (g y - mean (right q) S y)^2*den (right q) S y ≤
      loss (left q) S g y+loss (right q) S g y := by
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at hl hr
    linarith only [hl,hr,loss_nonneg (left q) S (mean (left q) S) y,
      loss_nonneg (right q) S (mean (right q) S) y]
  rw [hv]
  apply le_trans _ (div_le_div_of_nonneg_right h₀ (add_pos hp hn).le)
  rw [split_mean h hq y,pooled,pool_squares hp hn,gap]
  exact le_of_eq (by field_simp)

def sensitivity (S g : ℝ → ℝ) (q y : ℝ) :=
  gap S q y * overlap S q y * (variance source S g y-1)

theorem sensitivity_id (h : Response S g) (hq : 0 < q) (y : ℝ) :
    (∫ x, trans S g (S x) y ∂right q) = sensitivity S g q y := by
  have hs := h.fit.measurable
  have hp := pos (left_pos q) hs y
  have hn := pos (tail_pos hq) hs y
  have he (x) : trans S g (S x) y =
      (S x*lk S y x-g y*lk S y x)*(variance source S g y-1) := by
    unfold trans lk
    ring
  simp_rw [he]
  rw [integral_mul_const,integral_sub (first_int hs y) ((lk_int hs y).const_mul _),
    integral_const_mul,←mean_mul (tail_pos hq) hs]
  change (_-g y*den (right q) S y)*_ = _
  unfold sensitivity gap overlap
  rw [split_mean h hq y,pooled]
  field_simp
  ring

theorem stationarity (h : Response S g) (hq : 0 < q) :
    Integrable (sensitivity S g q) volume ∧
    0.04*(∫ x, S x-x ∂right q) = ∫ y, sensitivity S g q y := by
  simpa only [sensitivity_id h hq] using trans_tail h q

#print axioms point_variance
#print axioms stationarity
end AppendixE.Space
