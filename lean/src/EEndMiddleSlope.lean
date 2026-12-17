import EEndMiddleDeriv

/-! One-sided affine lower comparisons for the movement of the
exterior credit. The Gaussian score term has the favorable sign. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2600000
variable {z x : ℝ}

theorem rate_bound (hx : Window z x) {c m : ℝ} (hc : 0 < c) (hw : c ≤ w z x)
    (hm : 0 ≤ m) (ht : 2.125^2*0.291 ≤ m*c^3) :
    -m ≤ (h z x-cut z x)*rate z x := by
  have hp : 0 < w z x := hc.trans_le hw
  have hs := hx.order.2.2.2
  have hn : 0 ≤ h z x-cut z x := sub_nonneg.mpr hx.order.2.1
  have h₁ := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hn hp.le) hs 2) hx.slopes.2
    (by linarith [hx.slopes.1]) (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hw 3) hm
  apply le_of_mul_le_mul_left _ (show 0 < (w z x)^3 by positivity)
  linarith only [h₁,h₂,ht,congrArg (fun u => u*(h z x-cut z x)*(w z x)^2) (w_rate hx)]

theorem corr_rate (hx : Window z x) {c m e l : ℝ} (hc : 0 < c) (hw : c ≤ w z x)
    (hm : 0 ≤ m) (ht : 2.125^2*0.291 ≤ m*c^3) (he : h z x-x ≤ e)
    (hl : 0.08*0.291*(e+m) ≤ l) :
    ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt (fun t => corr z t+l*t) v x := by
  have hx' : 0 ≤ x := by linarith [hx.low,hx.first]
  have hp := AppendixD.Force.gamma_pos x
  have hs : 0 ≤ slope z := by linarith [hx.slopes.1]
  have hv := rate_bound hx hc hw hm ht
  have hh := gamma_anti (x:=x) (t:=cut z x) (by rw [abs_of_nonneg hx']; exact hx.order.1)
  have hq : 0 ≤ tail x-tail (cut z x) :=
    sub_nonneg.mpr (measureReal_mono (Ioi_subset_Ioi hx.order.1))
  let u := slope z*(tail x-tail (cut z x))-(h z x-x)*γ x+
    (h z x-cut z x)*rate z x*γ (cut z x)
  have h₁ : -(e+m)*γ x ≤ u := by
    unfold u
    linarith only [mul_nonneg hs hq,mul_le_mul_of_nonneg_right he hp.le,
      mul_le_mul_of_nonneg_right hv (AppendixD.Force.gamma_pos (cut z x)).le,
      mul_le_mul_of_nonneg_left hh hm]
  have h₂ : -(e+m) ≤ (u*γ x-J z x*(-(x/25)*γ x))/(γ x)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,
      mul_nonneg (J_nonneg hx) (mul_nonneg hx' hp.le)]
  have he' : 0 ≤ e+m := by linarith [hx.gap.1]
  have hd := (((dJ hx).div (d_gamma x) hp.ne').const_mul (0.08*slope z)).add
    ((hasDerivAt_id' x).const_mul l)
  refine ⟨_,?_,hd⟩
  unfold u at h₂
  linarith only [hl,mul_le_mul_of_nonneg_right hx.slopes.2 he',
    mul_le_mul_of_nonneg_left h₂ hs]

theorem monotone_corr (_hx : Window z x) (l : ℝ)
    (hd : ∀ t ∈ uIcc (right z) x, ∃ v, 0 ≤ v ∧ HasDerivAt (fun r => corr z r+l*r) v t) :
    MonotoneOn (fun r => corr z r+l*r) (uIcc (right z) x) := by
  apply monotoneOn_of_deriv_nonneg (convex_uIcc _ _)
  · intro t ht
    obtain ⟨_,_,h⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,_,h⟩ := hd t (interior_subset ht)
    exact h.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨_,hv,h⟩ := hd t (interior_subset ht)
  rwa [h.deriv]

theorem corr_after (hx : Window z x) (hr : right z ≤ x) :
    corr z (right z)-0.183*(x-right z) ≤ corr z x := by
  have hm := monotone_corr hx 0.183 (by
    intro t ht
    have hh := hx.between ht
    rw [uIcc_of_le hr] at ht
    have h₁ : 3.444 ≤ t-z := by
      have hq := ht.1
      unfold right at hq
      linarith [(radius hx.low hx.high).1]
    have h₂ : h z t-t ≤ 3.59 := by
      unfold h
      linarith only [hx.high,h₁,mul_le_mul_of_nonneg_right hh.slopes.2
        (show 0 ≤ t-z by linarith)]
    exact corr_rate hh (by norm_num) hh.gap.2.2.1 (m:=4.22) (by norm_num)
      (by norm_num) h₂ (by norm_num))
  linarith only [hm left_mem_uIcc right_mem_uIcc hr]

theorem corr_before (hx : Window z x) (hr : x ≤ right z) :
    corr z x ≤ corr z (right z)+0.163*(right z-x) := by
  have hm := monotone_corr hx 0.163 (by
    intro t ht
    have hh := hx.between ht
    rw [uIcc_of_ge hr] at ht
    exact corr_rate hh (by norm_num) (hh.before ht.2).2 (m:=2.48) (by norm_num)
      (by norm_num) hh.gap.2.1 (by norm_num))
  linarith only [hm right_mem_uIcc left_mem_uIcc hr]

#print axioms corr_after
#print axioms corr_before
end AppendixE.End.Ref.Mid
