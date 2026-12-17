import MBridgeBinaryComparison
import MBridgeBinaryBPairSupport
import BSpacing
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Jensen

/-! General endpoint test of Lemma 4.6.
The maximum argument adapts Appendix B's directed cosine comparison
to arbitrary frequency, risk level and separation window. -/
noncomputable section
namespace MainPaper.Separation
open MeasureTheory Real AppendixA AppendixB Set
set_option maxHeartbeats 1700000

def equal (d : ℝ) := PairSupport.f d 0

lemma equal_concave : ConcaveOn ℝ (Ioi (0:ℝ)) (fun d => log (equal d)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro r hr s hs a b ha hb hab
  simpa only [equal,smul_eq_mul,mul_zero,add_zero] using
    PairSupport.concave (show 0 < r from hr) (show 0 < s from hs) ha hb hab 0 0

lemma endpoint_test {δ R d : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) (hd' : d ≤ R) :
    min (equal δ) (equal R) ≤ equal d := by
  have hR := (hδ.trans_le hd).trans_le hd'
  have hx : d ∈ segment ℝ δ R := by rw [segment_eq_Icc (hd.trans hd')]; exact ⟨hd,hd'⟩
  have h := equal_concave.min_le_of_mem_segment hδ hR hx
  rcases min_choice (equal δ) (equal R) with e|e
  · rw [e]
    rw [min_eq_left (log_le_log (show 0 < equal δ from PairSupport.positive hδ 0) (min_eq_left_iff.mp e))] at h
    exact (log_le_log_iff (PairSupport.positive hδ 0) (PairSupport.positive (hδ.trans_le hd) 0)).mp h
  rw [e]
  rw [min_eq_right (log_le_log (show 0 < equal R from PairSupport.positive hR 0) (min_eq_right_iff.mp e))] at h
  exact (log_le_log_iff (PairSupport.positive hR 0) (PairSupport.positive (hδ.trans_le hd) 0)).mp h

variable {g : ℝ → ℝ} {s t l p δ R : ℝ}

lemma maximum_barrier (hg : Estimator g) (hl : 1 < l)
    (hm : AppendixA.slope g s = 0) (h : constant l / l ≤ risk g s)
    (hd : |t-s| ≤ π/√l/2) : constant l / l ≤ risk g t := by
  have hl' : 0 < l := by linarith
  obtain ⟨E,D,G,hE,hD,h0,h1,h2,_,hG⟩ := Locate.oriented hg.risk_diff hg.slope_diff hm
    (c:=constant l) (l:=l) (fun x => by linarith only [curvature hl hg x]) t
  have hk (x : ℝ) : (√l)^2*(constant l/l-E x) ≤ G x := by
    rw [sq_sqrt hl'.le,mul_sub,mul_div_cancel₀ _ hl'.ne']
    exact hG x
  have hp : √l*|t-s| ≤ π/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (sqrt_pos.mpr hl')).mp (by rw [div_right_comm]; exact hd)
  have hf := Locate.forward hE hD h0 hk (sqrt_pos.mpr hl') (abs_nonneg (t-s)) (by linarith [pi_pos])
  rw [h1,h2] at hf
  have ht := cos_nonneg_of_neg_pi_div_two_le_of_le
    (le_trans (neg_nonpos.mpr (by positivity)) (by positivity : 0 ≤ √l*|t-s|)) hp
  linarith only [hf,mul_nonneg (sub_nonneg.mpr h) ht]

structure Criteria (l p δ R : ℝ) : Prop where
  freq : 1 < l
  delta : 0 < δ
  order : δ ≤ R
  small : δ < π/√l
  level : l*p < constant l
  ends : 2*p < min (equal δ) (equal R)

namespace Criteria
variable (C : Criteria l p δ R)
include C

theorem close (hg : Estimator g) (hs : risk g s ≤ p) (ht : risk g t ≤ p)
    (hd : t-s ≤ R) : t-s < δ := by
  by_contra! h
  have he : equal (t-s) ≤ risk g s + risk g t := by
    simpa only [equal,PairSupport.f,exp_zero] using pair_le_risk hg s t
  linarith only [hs,ht,(C.ends.trans_le (endpoint_test C.delta h hd)).trans_le he]

theorem strict_segment (hg : Estimator g) (hs : risk g s ≤ p) (ht : risk g t ≤ p)
    (hst : s ≤ t) (hd : t-s ≤ R) : StrictConvexOn ℝ (Icc s t) (risk g) := by
  have hl : 0 < l := by linarith only [C.freq]
  have hc : ContinuousOn (risk g) (Icc s t) :=
    fun x _ => (hg.risk_diff x).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hc
  have hm : p < constant l/l := (lt_div_iff₀ hl).mpr (by rw [mul_comm]; exact C.level)
  have hh : risk g x < constant l/l := by
    by_contra! h
    have ha : s < x := hx.1.lt_of_ne (by rintro rfl; linarith)
    have hb : x < t := hx.2.lt_of_ne (by rintro rfl; linarith)
    have hp := (hmx.isLocalMax (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (hg.risk_diff x)
    have hu := (C.close hg hs ht hd).trans C.small
    rcases le_total (x-s) (t-x) with hw|hw
    · have he : |s-x| ≤ π/√l/2 := abs_le.mpr ⟨by linarith,by linarith⟩
      exact hm.not_ge ((maximum_barrier hg C.freq hp h he).trans hs)
    have he : |t-x| ≤ π/√l/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact hm.not_ge ((maximum_barrier hg C.freq hp h he).trans ht)
  apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _) hc
  intro y hy
  have he : risk g y < constant l/l := lt_of_le_of_lt (hmx hy) hh
  change 0 < deriv (deriv (risk g)) y
  linarith only [(lt_div_iff₀ hl).mp he,second C.freq hg y]

theorem separation_test (hg : Estimator g) (hs : risk g s ≤ p) (ht : risk g t ≤ p)
    (hd : |s-t| ≤ R) : StrictConvexOn ℝ (uIcc s t) (risk g) := by
  rcases le_total s t with h|h
  · rw [uIcc_of_le h]
    exact C.strict_segment hg hs ht h (by linarith only [neg_le_abs (s-t),hd])
  rw [uIcc_comm,uIcc_of_le h]
  exact C.strict_segment hg ht hs h ((le_abs_self _).trans hd)

theorem minima (hg : Estimator g) (hs : risk g s ≤ p) (ht : risk g t ≤ p)
    (h1 : IsLocalMin (risk g) s) (h2 : IsLocalMin (risk g) t) (hne : s ≠ t) : R < |s-t| := by
  by_contra! hd
  have hc := C.separation_test hg hs ht hd
  exact hne (hc.eq_of_isMinOn
    (.of_isLocalMinOn_of_convexOn left_mem_uIcc (h1.on _) hc.convexOn)
    (.of_isLocalMinOn_of_convexOn right_mem_uIcc (h2.on _) hc.convexOn)
    left_mem_uIcc right_mem_uIcc)

theorem components (hg : Estimator g) (hs : risk g s ≤ p) (ht : risk g t ≤ p)
    (hne : connectedComponentIn {x | risk g x ≤ p} s ≠
      connectedComponentIn {x | risk g x ≤ p} t) : R < |s-t| := by
  by_contra! hd
  have hc := (C.separation_test hg hs ht hd).convexOn
  have hl : uIcc s t ⊆ {x | risk g x ≤ p} := by
    intro y hy
    rw [← segment_eq_uIcc] at hy
    exact (hc.le_max_of_mem_segment left_mem_uIcc right_mem_uIcc hy).trans (max_le hs ht)
  exact hne (connectedComponentIn_eq
    (isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hl right_mem_uIcc))

#print axioms separation_test
#print axioms minima
#print axioms components
end Criteria
end MainPaper.Separation
