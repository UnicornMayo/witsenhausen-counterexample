import EFitEndLaw

/-! The terminal-share inequality for an arbitrary observation and
its integrated consequence, in the centered coordinates of Lemma E.3. -/
noncomputable section
namespace AppendixE.Fit
open Real Set MeasureTheory AppendixA AppendixD AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {S g : ℝ → ℝ} {y p q z t a L : ℝ}

theorem project_atom {d u m h : ℝ} (hd : 0 < d) (hu : 0 < u) (ha : 0 < a)
    (ht : m ≤ t) :
    (t-m)^2*(d*u/(d+a*u)) ≤ d*max (h-m) 0 ^ 2/a+(h-t)^2*u := by
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  rcases _root_.le_total h m with hm|hm
  · rw [max_eq_right (sub_nonpos.mpr hm),zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div]
    have hh : (t-m)^2 ≤ (h-t)^2 := by
      rw [←neg_sub t h,neg_sq]
      exact pow_le_pow_left₀ (sub_nonneg.mpr ht) (by linarith) 2
    linarith only [mul_le_mul_of_nonneg_right hh (mul_pos hd hu).le,
      show 0 ≤ (h-t)^2*u*(a*u) by positivity,show (0:ℝ)/a=0 by ring]
  rw [max_eq_left (sub_nonneg.mpr hm)]
  apply le_of_mul_le_mul_left _ ha
  field_simp
  linarith only [sq_nonneg (d*(h-m)+a*u*(h-t))]

theorem share_point (hs : Response S g) (hr : Retained S g y p q z)
    (ha : 0 < a) (ht : 0.375 ≤ t) (v : ℝ) :
    Overlap.charge (region p q) (End.atom a t) (relative S z) id v / a ≤
      residue S g p q (z+v)/a + riskAt g (z+t) (v-t) := by
  have hc := centered_end hs hr
  have hd := pos hc.mass hc.measurable v
  have hm := (abs_le.mp (hc.meanAbs v)).2.trans ht
  have hh := project_atom hd (phi_pos (v-t)) ha hm (h:=g (z+v)-z)
  rw [End.charge_atom ha]
  unfold End.interaction
  refine hh.trans_eq ?_
  rw [relative_den,relative_mean hs.fit.measurable (hr.seg.left.trans hr.seg.right)]
  unfold residue riskAt err
  rw [show z+t+(v-t)=z+v by ring,sub_sub_sub_cancel_right]
  ring

theorem share_projection (hs : Response S g) (hr : Retained S g y p q z)
    (ha : 0 < a) (ht : 0.375 ≤ t) :
    penalty (region p q) (End.atom a t) (relative S z) id / a ≤
      share S g p q/a + risk g (z+t) := by
  have hc := centered_end hs hr
  have hi := ((terminal_identity (mono_response hs) hs.fit.regular
    (hr.seg.left.trans hr.seg.right)).1.comp_add_left z).div_const a
  have hj := (hs.fit.regular.int_risk (z+t)).comp_sub_right t
  have hh := integral_mono (hc.atomInt ha t) (hi.add hj) (share_point hs hr ha ht)
  rw [integral_add' hi hj,integral_div,integral_div,integral_add_left_eq_self,
    integral_sub_right_eq_self] at hh
  exact hh

def lowerBinary (t L : ℝ) := End.binary t L *
  (max (1-0.0107*exp (0.0107/2)/t*(0.375/2+(exp (0.375*(t/2+L/t))-0.96)/0.375)) 0)^2

theorem actual_binary (hs : Response S g) (hr : Retained S g y p q z)
    (ha : 0 < a) (ht : 3.80 ≤ t) (hl : 0.375*t/2 ≤ L)
    (hL : L ≤ log (mass p q/a) - 0.0107/2) :
    lowerBinary t L ≤ share S g p q/a + risk g (z+t) := by
  rw [←region_mass (hr.seg.left.trans hr.seg.right)] at hL
  exact ((centered_end hs hr).binary_end ha ht hl hL).trans
    (share_projection hs hr ha (by linarith))

#print axioms share_projection
#print axioms actual_binary
end AppendixE.Fit
