import APairGate
import APairD
noncomputable section
namespace AppendixA.Pair
open Real
set_option maxHeartbeats 1200000

theorem trigger {D d h z β E l : ℝ}
    (hD : D = E*cosh h) (hz : z = E*sinh h) (hd : z = h+d)
    (hE : 0 < E) (hE' : E < 1) (h1 : 1 ≤ D)
    (hl : 0 ≤ l) (hg : l*(cosh h-1) ≤ h*sinh h - 2*(cosh h - 1))
    (he : (D-1)*(D-β) ≤ d*z) : 1+l < β := by
  by_contra! hc
  have hbound := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h1)
  have HI : D^2-z^2 = E^2 := by
    rw [hD,hz]
    linarith only [congrArg (fun x => E^2*x) (cosh_sq_sub_sinh_sq h)]
  have hi : l*(D-E) ≤ h*z-2*(D-E) := by
    rw [hD,hz]
    linarith only [mul_le_mul_of_nonneg_left hg hE.le]
  have hz' : d*z = z^2-h*z := by rw [hd];ring
  linarith only [hbound,HI,hi,he,hz',mul_nonneg hl (sub_nonneg.mpr hE'.le),sq_pos_of_pos (sub_pos.mpr hE')]

theorem hard_data {t y D d h z β W E : ℝ}
    (ht : 0 < t) (ht' : t ≤ 0.46) (hy : 2 ≤ y)
    (hh : 0 < h) (heq : h=t*y) (hw : W=exp (5-y^2)) (hb : β*(1+W) = coeff t)
    (hD : D = E*cosh h) (hz : z = E*sinh h) (hd : z = h+d)
    (hE : 0 < E) (hE' : E < 1) (h1 : 1 ≤ D)
    (he : (D-1)*(D-β) ≤ d*z) :
    h ≤ 1 ∧ 1 < β ∧ 7.5 ≤ y^2 ∧ 0 ≤ 6.2-16*t := by
  have hw' : 0 < W := hw ▸ exp_pos _
  have hlt : h ≤ 1 := by
    by_contra! hx
    have hc := trigger hD hz hd hE hE' h1 (by norm_num : (0:ℝ) ≤ 1/7) (H_large hx.le) he
    linarith only [hc,hb,coeff_le t ht ht',mul_pos (show 0 < β by linarith) hw']
  have hc := trigger hD hz hd hE hE' h1 (show 0 ≤ h^2/7 by positivity) (H_small hh.le hlt) he
  have hc' : 1 < β := by linarith [sq_nonneg h]
  rw [coeff] at hb
  have h4 : 4*t^2 ≤ h^2 := by
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left (show 4 ≤ y^2 by nlinarith) (sq_nonneg t)]
  have hi : W < t^2*(5.7-4/7-16*t) := by
    linarith only [h4,hc,hb,mul_le_mul_of_nonneg_right hc'.le hw'.le]
  have hy' : 7.5 ≤ y^2 := by
    rw [hw] at hi
    have hu := exp_lt_exp.mp ((hi.trans (coeffGap ht)).trans negExp25)
    linarith
  have hk : 0 ≤ 6.2-16*t := by
    have hp := pos_of_mul_pos_right (hw'.trans hi) (sq_nonneg _)
    linarith
  exact ⟨hlt,hc',hy',hk⟩

theorem hard_limit {t y h q D d z β W P N : ℝ}
    (ht : 0 < t) (ht' : t ≤ 0.46) (hy : 2 ≤ y)
    (hh : 0 < h) (heq : h=t*y) (hw : W=exp (5-y^2)) (hb : β*(1+W) = coeff t)
    (hD : D = exp (-q)*cosh h) (hz : z = exp (-q)*sinh h) (hd : z = h+d)
    (hq : q=t^2/2) (hq' : 0 < q) (hu : q ≤ 0.106)
    (h1 : 1 ≤ D-d) (hd' : 0 ≤ d) (hpos : 0 < D-β)
    (hp : P*(D+d) = (D-1+z)^2) (hn : N*(D-d) = (D-1-z)^2)
    (hP : 0 ≤ P+N) (hbar : P+N ≤ 4*(D-1+q))
    (he : (D-1)*(D-β) ≤ d*z) :
    0 ≤ 6.2-16*t ∧ d/(D-β) < 1 ∧
      1.062*(d/(D-β))^2*(P+N)-d/(D-β)*(P-N) ≤ (1.062-1)*(P+N) := by
  have hE : exp (-q) < 1 := by rw [exp_lt_one_iff]; linarith
  obtain ⟨hl,hβ,hy',hk⟩ := hard_data ht ht' hy hh heq hw hb hD hz hd
    (exp_pos _) hE (by linarith) he
  have h15 : 15*q ≤ h^2 := by
    rw [heq,hq]
    linarith only [mul_le_mul_of_nonneg_right hy' (sq_nonneg t)]
  have hΔ := delta_lower hh heq hq hq'.le hu hD rfl (show 6.75 ≤ y^2 by linarith)
  have hx := slopeOdd hh hq'.le hu h15 hD hz rfl
  have hr : psi h*d ≤ h*(D-β) := by
    rw [show d = z-h by linarith]
    apply slope_ratio ht (by linarith : 0 < y) hy' hh heq hl (by rw [← hq]) hw hβ hb hΔ
    rwa [← hq]
  have hV : psi h*(d/(D-β)) ≤ h := by
    rw [← mul_div_assoc,div_le_iff₀ hpos];exact hr
  have hv : d/(D-β) < 1 := by
    apply lt_of_mul_lt_mul_left _ (by unfold psi; positivity : 0 ≤ psi h)
    apply lt_of_le_of_lt hV
    unfold psi
    linarith
  have hs := slopeZ hh hq'.le h15 hD hz rfl (by linarith)
  have hs' : theta h*D ≤ 13/15-q/6 := hD.symm ▸ slopeD hh hq'.le hu
  have ha := drift hd hh hd' h1 hP hp hn hbar hs hs' hu
  exact ⟨hk,hv,debit hh hl (div_nonneg hd' hpos.le) hP ha hV⟩

end AppendixA.Pair
