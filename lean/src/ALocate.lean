import ALocateOde

/-! Location of low-cost actions in Appendix A. The hypotheses are
the risk curvature and separation estimates of the preceding sections. -/
noncomputable section
namespace AppendixA
open Real Set
set_option maxHeartbeats 1500000
namespace Locate

lemma trig_limit {x : ℝ} (hx : 0.62 ≤ x) (hp : x ≤ π/2) :
    0.579 ≤ sin x ∧ cos x ≤ 0.816 := by
  have hs := (abs_le.mp (sin_bound (x:=0.62) (by norm_num))).1
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.62)] at hs
  have ht : 0.579 ≤ sin x := by
    linarith only [sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hp hx,hs]
  refine ⟨ht,?_⟩
  by_contra! hg
  linarith only [sin_sq_add_cos_sq x,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.579) ht 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.816) hg.le 2]

lemma short_exclusion {v d r x : ℝ} (hr : 0.20 ≤ r)
    (hx : 0.62 ≤ x) (hpi : x ≤ π/2)
    (hf : 0.31-r*cos x ≤ v) (hd : 2*r*sin x ≤ d) :
    0.48 ≤ v + d^2 / (4*(1/25)) := by
  obtain ⟨hs,hc⟩ := trig_limit hx hpi
  have hp : 0 < r := by linarith
  have hd' : 1.158*r ≤ d := by linarith only [hd,mul_le_mul_of_nonneg_left hs hp.le]
  have hv : 0.31-0.816*r ≤ v := by linarith only [hf,mul_le_mul_of_nonneg_left hc hp.le]
  rw [show d^2/(4*(1/25)) = 6.25*d^2 by ring]
  linarith only [hv,hr,sq_nonneg (r-0.20),pow_le_pow_left₀ (by positivity) hd' 2]

lemma long_exclusion {v d x : ℝ} (hp : 0 ≤ v)
    (hx : π/2 ≤ x) (hpi : x ≤ π)
    (hb : 0.20 ≤ (0.31-v)*cos x+d*sin x/2) :
    0.48 ≤ v + d^2/(4*(1/25)) := by
  by_contra! hcost
  rw [show d^2/(4*(1/25)) = 6.25*d^2 by ring] at hcost
  have hv : v ≤ 0.48 := by linarith only [hcost,sq_nonneg d]
  have hn := cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [pi_pos])
  have hh := sin_sq_add_cos_sq x
  rcases le_total v 0.31 with h|h
  · have hs : 0.20 ≤ d*sin x/2 := by
      linarith only [hb,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hn]
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.20) hs 2
    linarith only [hcost,hp,hsq,sq_nonneg (d*cos x),congrArg (fun y => d^2*y) hh]
  · have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.20) hb 2
    have hc : ((0.31-v)*cos x+d*sin x/2)^2 ≤ (v-0.31)^2+d^2/4 := by
      linarith only [sq_nonneg ((0.31-v)*sin x-d*cos x/2),
        congrArg (fun y => ((v-0.31)^2+d^2/4)*y) hh]
    linarith only [hcost,hsq,hc,hv,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)]

end Locate
open Locate
theorem locate_two {e d dd : ℝ → ℝ} {m s : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hm : e m ≤ 0.34) (hcurv : ∀ x, 1.031 - 3 * e x ≤ dd x)
    (hs : |s-m| ≤ 1.8) :
    (1.031/3-e m)*(1.5-0.5*|s-m|)*|s-m|^2 ≤ e s-e m := by
  obtain ⟨E,D,G,hE,hD,h0,h1,h2,_,hG⟩ := oriented he hd hdm hcurv s
  have hk (x : ℝ) : (√3)^2*(1.031/3-E x) ≤ G x := by
    rw [sq_sqrt (by norm_num)]
    linarith only [hG x]
  have hf := forward hE hD h0 hk (by positivity) (abs_nonneg _) (scaled_pi (abs_nonneg _) hs)
  rw [h1,h2] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left (cosine (abs_nonneg _) hs)
    (show 0 ≤ 1.031/3-e m by linarith)]

theorem locate_one {e d dd : ℝ → ℝ} {m s : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hm : e m ≤ 0.11) (hcurv : ∀ x, 1.24 - 4 * e x ≤ dd x)
    (hs : |s-m| ≤ 1.5) (hp : 0 ≤ e s)
    (hcost : e s + (d s)^2/(4*(1/25)) < 0.48) : |s-m| < 0.31 := by
  obtain ⟨E,D,G,hE,hD,h0,h1,h2,h3,hG⟩ := oriented he hd hdm hcurv s
  have hk (x : ℝ) : (2:ℝ)^2*(0.31-E x) ≤ G x := by linarith only [hG x]
  have hpi : 2*|s-m| ≤ π := by linarith [pi_gt_d2]
  rw [← h1] at hm
  rw [← h2] at hp
  rw [← h2,← h3] at hcost
  by_contra! hb
  apply not_le.mpr hcost
  rcases le_total (2*|s-m|) (π/2) with ht|ht
  · exact short_exclusion (by linarith : 0.20 ≤ 0.31-E 0) (by linarith) ht
      (forward hE hD h0 hk (by norm_num) (abs_nonneg _) hpi)
      (slope hE hD h0 hk (by norm_num) (abs_nonneg _) ht)
  · exact long_exclusion hp ht hpi ((show 0.20 ≤ 0.31-E 0 by linarith).trans
      (backward hE hD hk (by norm_num) (abs_nonneg _) hpi))

#print axioms locate_one
#print axioms locate_two
end AppendixA
