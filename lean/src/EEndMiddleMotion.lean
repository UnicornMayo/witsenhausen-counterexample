import EEndMiddlePoly

/-! Two secants suffice for the moving switch on the full middle
window. Integrating with the signed Gaussian support avoids a separate
argument about where the minimizing switch is located. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set
set_option maxHeartbeats 2800000
variable {z x : ℝ}

def test (a b z t : ℝ) := 0.04*(t-z)^2-a*(t-z+b*z)^2-0.085*(t-right z)+i z t
def debit (z : ℝ) := 0.021+0.0008*(z-7.30)+0.0001*(z-7.30)^2

theorem secant (a b z x : ℝ) :
    test a b z x-test a b z (right z) =
      (x-right z)*(0.04*(x-z+R z)-a*(x-z+R z+2*b*z)-0.085+
        0.04*(1-slope z)*(h z x-x+(h z (right z)-right z)))+
      corr z x-corr z (right z) := by
  unfold test i h right;ring

theorem after (hx : Window z x) (hr : right z ≤ x) :
    test 0.00144 0.14 z (right z)+0.13*(x-right z) ≤ test 0.00144 0.14 z x := by
  have hq := at_right hx.low hx.high
  obtain ⟨hl,hu⟩ := radius hx.low hx.high
  have hh : 3.444 ≤ x-z := by unfold right at hr;linarith
  have hs := mul_le_mul (show 0.709 ≤ 1-slope z by linarith [hx.slopes.2])
    (add_le_add hx.gap.1 hq.gap.1) (by norm_num) (by linarith [hx.slopes.2])
  have he : 0.313 ≤ 0.04*(x-z+R z)-0.00144*(x-z+R z+2*0.14*z)-0.085+
      0.04*(1-slope z)*(h z x-x+(h z (right z)-right z)) :=
    by linarith only [hs,hl,hh,hx.high]
  linarith only [corr_after hx hr,secant 0.00144 0.14 z x,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr)]

theorem before (hx : Window z x) (hr : x ≤ right z) :
    test 0.0008 0.08 z x ≤ test 0.0008 0.08 z (right z)-0.13*(right z-x) := by
  have hq := at_right hx.low hx.high
  have hs := mul_le_mul (show 0.709 ≤ 1-slope z by linarith [hx.slopes.2])
    (add_le_add (hx.before hr).1 (hq.before le_rfl).1) (by norm_num) (by linarith [hx.slopes.2])
  have he : 0.293 ≤ 0.04*(x-z+R z)-0.0008*(x-z+R z+2*0.08*z)-0.085+
      0.04*(1-slope z)*(h z x-x+(h z (right z)-right z)) :=
    by linarith only [hs,(radius hx.low hx.high).1,hx.first,hx.high]
  linarith only [corr_before hx hr,secant 0.0008 0.08 z x,
    mul_le_mul_of_nonpos_left he (sub_nonpos.mpr hr)]

theorem signed (hx : Window z x) (ha : alpha z ≤ 0.022) (hv : u z ≤ 0.004)
    (hb : -debit z ≤ test 0.00144 0.14 z (right z)+A (-z)-err (size z))
    (hc : test 0.0008 0.08 z (right z)+A (-z)+0.0003 ≤ debit z) :
    (right z ≤ x → -debit z+0.13*(x-right z) ≤ slopeJ z (i z) x) ∧
    (x ≤ right z → slopeJ z (i z) x ≤ debit z-0.13*(right z-x)) := by
  obtain ⟨_,_,h₁,h₂⟩ := predictor hx.low hx.high hx.first
  obtain ⟨h₃,h₄⟩ := Pbounds hx.low hx.high hx.first ha hv
    (r:=size z) (by unfold size;linarith [hx.low]) (by unfold size;linarith [hx.last])
  unfold slopeJ
  constructor
  · intro hr
    have hs := after hx hr
    unfold test at hb hs
    linarith only [hs,hb,h₂,h₃]
  intro hr
  have hs := before hx hr
  unfold test at hc hs
  linarith only [hs,hc,h₁,h₄]

theorem charge_price (hl : 7.30 ≤ z) (hu : z < 17) {g : ℝ} (hg : |g| ≤ debit z) :
    0 < 0.13-right z*g/75 ∧
    charge (right z) g 0.13 ≤ γ (right z)*(debit z)^2*100/23 := by
  obtain ⟨h₁,h₂⟩ := radius hl hu
  have hs : debit z ≤ 0.04 := by
    unfold debit
    linarith only [hu,pow_le_pow_left₀ (sub_nonneg.mpr hl)
      (show z-7.30 ≤ 9.70 by linarith) 2]
  have hp : right z ≤ 21 := by unfold right;linarith
  have hn : 0 ≤ right z := by unfold right;linarith
  have ht : 0.115 ≤ 0.13-right z*g/75 := by
    linarith only [mul_le_mul_of_nonneg_left ((abs_le.mp hg).2.trans hs) hn,hp]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  refine ⟨by linarith,?_⟩
  rw [charge,div_le_iff₀ (by linarith)]
  have hw := AppendixD.Force.gamma_pos (right z)
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hw.le (sq_nonneg (debit z))),
    mul_le_mul_of_nonneg_left hh hw.le]

theorem motion (hx : Window z x) (ha : alpha z ≤ 0.022) (hv : u z ≤ 0.004)
    (hb : -debit z ≤ test 0.00144 0.14 z (right z)+A (-z)-err (size z))
    (hc : test 0.0008 0.08 z (right z)+A (-z)+0.0003 ≤ debit z) (ε : ℝ) :
    terminal z ε (I z) (right z)-γ (right z)*(debit z)^2*100/23 ≤ terminal z ε (I z) x := by
  have hd (y : ℝ) (hy : y ∈ uIcc (right z) x) :
      HasDerivAt (terminal z ε (I z)) (slopeJ z (i z) y*γ y) y :=
    terminal_deriv _ _ (dI (hx.between hy))
  have hg : 0 ≤ debit z := by unfold debit;have ht := sub_nonneg.mpr hx.low; positivity
  rcases _root_.le_total (right z) x with hr|hr
  · obtain ⟨h₁,h₂⟩ := charge_price hx.low hx.high (g:=-debit z) (by rw [abs_neg,abs_of_nonneg hg])
    refine le_trans (sub_le_sub_left h₂ _) (Term.signed_move (by norm_num) h₁ hd ?_)
    intro y hy
    have hh := (signed (hx.between hy) ha hv hb hc).1
    rw [uIcc_of_le hr] at hy
    exact mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (hh hy.1))
  obtain ⟨h₁,h₂⟩ := charge_price hx.low hx.high (g:=debit z) (by rw [abs_of_nonneg hg])
  refine le_trans (sub_le_sub_left h₂ _) (Term.signed_move (by norm_num) h₁ hd ?_)
  intro y hy
  have hh := (signed (hx.between hy) ha hv hb hc).2
  rw [uIcc_of_ge hr] at hy
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr) (by linarith only [hh hy.2])

#print axioms motion
end AppendixE.End.Ref.Mid
