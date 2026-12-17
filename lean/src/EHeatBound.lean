import EHeatLogistic

/-! A paired derivative bound on the two sides of the logistic switch.
Only the original function is assumed integrable, and no improper
change of variables is needed. -/
noncomputable section
namespace AppendixE.Laplace
open Real MeasureTheory Filter Set Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8500

variable {s K d L : ℝ} {f H h : ℝ → ℝ}
def cut (d L y : ℝ) := d*(y-d/2)-L

theorem dcut (d L y : ℝ) : HasDerivAt (cut d L) d y := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' y).sub_const (d/2)).const_mul d).sub_const L)

theorem limit_cut (hd : 0 < d) (L : ℝ) : Tendsto (cut d L) atTop atTop ∧
    Tendsto (fun y => - cut d L (-y)) atTop atTop := by
  constructor
  · exact tendsto_atTop.2 fun b => (eventually_ge_atTop ((b+L)/d+d/2)).mono fun x hx => by
      have ht := (div_le_iff₀ hd).mp (show (b+L)/d ≤ x-d/2 by linarith)
      unfold cut; linarith
  exact tendsto_atTop.2 fun b => (eventually_ge_atTop ((b-L)/d-d/2)).mono fun x hx => by
    have ht := (div_le_iff₀ hd).mp (show (b-L)/d ≤ x+d/2 by linarith)
    unfold cut; linarith

theorem integrate (hs : 0 ≤ s) (hu : s < 1) (hd : 0 < d) (hK : 0 ≤ K)
    (hf : Integrable f volume) (hh : ∀ x, HasDerivAt H (h x) x)
    (hH : Tendsto H (cocompact ℝ) (𝓝 0))
    (hb : ∀ y, f y ≤ h y + K*d*(E (-s) (cut d L y)*q (cut d L y))) :
    (∫ y, f y) ≤ K*moment s := by
  let c := L/d+d/2
  have hc : cut d L c = 0 := by unfold c cut;field_simp;ring
  have hdL (y : ℝ) : HasDerivAt (fun x => H x-K*U s 81 (-cut d L x))
      (h y-K*(grad s 81 (-cut d L y)*(-d))) y :=
    (hh y).sub (((dU hu 81 _).comp y (dcut d L y).neg).const_mul K)
  have hs' : -s < 1 := by linarith
  have hdR (y : ℝ) : HasDerivAt (fun x => H x+K*U (-s) 80 (cut d L x))
      (h y+K*(grad (-s) 80 (cut d L y)*d)) y :=
    (hh y).add (((dU hs' 80 _).comp y (dcut d L y)).const_mul K)
  have hav (b : ℝ) (hl : -b ≤ c) (hr : c ≤ b) :
      (∫ x in -b..b, f x) ≤
        (H b+K*U (-s) 80 (cut d L b)) - (H (-b)-K*U s 81 (-cut d L (-b))) + K*moment s := by
    have left := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hl
      (fun y _ => (hdL y).continuousAt.continuousWithinAt)
      (fun y _ => (hdL y).hasDerivWithinAt) hf.integrableOn
    have right := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hr
      (fun y _ => (hdR y).continuousAt.continuousWithinAt)
      (fun y _ => (hdR y).hasDerivWithinAt) hf.integrableOn
    have pos : 0 ≤ K*d := mul_nonneg hK hd.le
    specialize left (fun x hx => by
      have hx' : 0 ≤ -cut d L x := by
        unfold cut; linarith only [show d*(c-d/2)-L=0 from hc,
          mul_le_mul_of_nonneg_left hx.2.le hd.le]
      have ht := upper hs hx'
      rw [even,show E s (-cut d L x) = E (-s) (cut d L x) by unfold E;rw [mul_neg,neg_mul]] at ht
      linarith only [hb x,mul_le_mul_of_nonneg_left ht pos])
    specialize right (fun x _ => by
      linarith only [hb x,mul_le_mul_of_nonneg_left (lower (neg_nonpos.mpr hs) (cut d L x)) pos])
    rw [hc] at left right
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a:=-b) (b:=c)) (hf.intervalIntegrable (a:=c) (b:=b))]
    unfold moment
    simp only [neg_zero] at left
    linarith only [left,right]
  obtain ⟨hr,hl⟩ := limit_cut hd L
  rw [cocompact_eq_atBot_atTop] at hH
  have hR := (hH.mono_left (show atTop ≤ atBot ⊔ (atTop : Filter ℝ) from le_sup_right)).add
    (((U_zero hs' 80).comp hr).const_mul K)
  have hL := ((hH.mono_left le_sup_left).comp tendsto_neg_atTop_atBot).sub
    (((U_zero hu 81).comp hl).const_mul K)
  have ht := (hR.sub hL).add_const (K*moment s)
  simp only [mul_zero,sub_zero,add_zero,zero_add] at ht
  refine le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id) ht ?_
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (-c)] with b hb ha
  exact hav b (by linarith) hb

#print axioms integrate
end AppendixE.Laplace
