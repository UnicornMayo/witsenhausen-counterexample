import ALocal
import BBounds
import BBinary

/-! Separation for the risk centers and comparison sites. For strict
convexity, test a possible high interior maximum against the nearer
endpoint with the directed cosine comparison. -/
noncomputable section
namespace AppendixB
open AppendixA Real Set
set_option maxHeartbeats 1400000

variable {g : ℝ → ℝ} {m n z w ξ η : ℝ} {A C : Bool}

theorem low_risk_close (hg : Estimator g) (hl : risk g m ≤ 46/135)
    (hr : risk g n ≤ 46/135) (hd : |m-n| ≤ 3.6) : |m-n| < 1.5 := by
  by_contra! h
  linarith only [hl,hr,(wall_near h hd).trans_le (pair_le_risk hg n m)]

theorem strict_increase (hg : Estimator g) (hm : AppendixA.slope g m = 0) (hl : risk g m ≤ 0.34)
    (hd : |n-m| ≤ 1.5) (hne : m ≠ n) : risk g m < risk g n := by
  have h := locate_two hg.risk_diff hg.slope_diff hm hl
    (fun x => (hg.curvature x (hg.int_curve x)).1) (s:=n) (by linarith)
  have h0 : 0 < |n-m| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by linarith))
    (pow_pos h0 2)) h)

theorem center_spacing (hg : Estimator g) (hm : AppendixA.slope g m = 0) (hn : AppendixA.slope g n = 0)
    (hl : risk g m ≤ 0.34) (hr : risk g n ≤ 0.34) (hne : m ≠ n) : 3.6 < |m-n| := by
  by_contra! hd
  have hu := (low_risk_close hg (m:=m) (n:=n) (by linarith) (by linarith) hd).le
  have h := strict_increase hg hn hr hu hne.symm
  rw [abs_sub_comm] at hu
  exact h.not_ge (strict_increase hg hm hl hu hne).le

theorem center_level (hz : Site g m A z ξ) : risk g m ≤ 0.34 := by
  cases A <;> simp only [Site,Bool.false_eq_true,↓reduceIte] at hz
  · exact hz.2.2.1
  · linarith only [hz.2.1]

theorem site_spacing (hg : Estimator g) (hz : Site g m A z ξ)
    (hw : Site g n C w η) (hne : m ≠ n) :
    3.6 < |z-w| ∧ (A = true ∨ C = true → 4.2 < |z-w|) := by
  have hc := center_spacing hg hz.1 hw.1 (center_level hz) (center_level hw) hne
  have ht := hw.displacement
  rw [abs_sub_comm] at ht
  have hl : 1.5 ≤ |z-w| := by
    linarith only [hc,abs_sub_le m z n,abs_sub_le z w n,hz.displacement,ht]
  have hz' := (hz.data hg).2.2.1
  have hw' := (hw.data hg).2.2.1
  have hh : 3.6 < |z-w| := by
    by_contra! hu
    have h := (wall_near hl hu).trans_le (pair_le_risk hg w z)
    split at hz' <;> split at hw' <;> linarith only [h,hz',hw']
  refine ⟨hh,?_⟩
  intro ha
  by_contra! hu
  have h := (wall_middle hh.le hu).trans_le (pair_le_risk hg w z)
  rcases ha with rfl | rfl
  · simp only [ite_true] at hz'
    split at hw' <;> linarith only [h,hz',hw']
  · simp only [ite_true] at hw'
    split at hz' <;> linarith only [h,hz',hw']

/-- A stationary point of high risk cannot have a nearby low-risk action. -/
theorem maximum_barrier (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hl : 1.031/3 ≤ risk g m) (hd : |n-m| ≤ 0.75) : 1.031/3 ≤ risk g n := by
  obtain ⟨E,D,G,hE,hD,h0,h1,h2,_,hG⟩ := Locate.oriented hg.risk_diff hg.slope_diff hm
    (c:=1.031) (l:=3) (fun x => (hg.curvature x (hg.int_curve x)).1) n
  have hk (x : ℝ) : (√3)^2*(1.031/3-E x) ≤ G x := by
    rw [sq_sqrt (by norm_num)]
    linarith only [hG x]
  have hp : √3*|n-m| ≤ π/2 := by
    linarith only [pi_gt_d2,mul_le_mul_of_nonneg_right Locate.sq3 (abs_nonneg (n-m)),hd]
  have hf := Locate.forward hE hD h0 hk (by positivity) (abs_nonneg (n-m)) (by linarith [pi_pos])
  rw [h1,h2] at hf
  have ht := cos_nonneg_of_neg_pi_div_two_le_of_le
    (le_trans (neg_nonpos.mpr (by positivity)) (by positivity : 0 ≤ √3*|n-m|)) hp
  linarith only [hf,mul_nonneg (sub_nonneg.mpr hl) ht]

theorem strict_segment (hg : Estimator g) (hl : risk g m ≤ 46/135)
    (hr : risk g n ≤ 46/135) (hd : |m-n| ≤ 3.6) (hmn : m ≤ n) :
    StrictConvexOn ℝ (Icc m n) (risk g) := by
  have hu := low_risk_close hg hl hr hd
  have hc : ContinuousOn (risk g) (Icc m n) :=
    fun x _ => (hg.risk_diff x).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmn) hc
  have hh : risk g x < 1.031/3 := by
    by_contra! h
    have ha : m < x := hx.1.lt_of_ne (by rintro rfl; linarith)
    have hb : x < n := hx.2.lt_of_ne (by rintro rfl; linarith)
    have hp := (hmx.isLocalMax (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (hg.risk_diff x)
    rw [abs_of_nonpos (sub_nonpos.mpr hmn)] at hu
    rcases le_total (x-m) (n-x) with ht|ht
    · have hw : |m-x| ≤ 0.75 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith only [hl,maximum_barrier hg hp h hw]
    · have hw : |n-x| ≤ 0.75 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith only [hr,maximum_barrier hg hp h hw]
  apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _) hc
  intro y hy
  change 0 < deriv (deriv (risk g)) y
  rw [show deriv (risk g) = AppendixA.slope g by funext t; exact (hg.risk_diff t).deriv,
    (hg.slope_diff y).deriv]
  have he : risk g y ≤ risk g x := hmx hy
  linarith only [he,hh,(hg.curvature y (hg.int_curve y)).1]

theorem gaussian_separation (hg : Estimator g) (hl : risk g m ≤ 46/135)
    (hr : risk g n ≤ 46/135) (hd : |m-n| ≤ 3.6) :
    StrictConvexOn ℝ (uIcc m n) (risk g) := by
  rcases le_total m n with h|h
  · rw [uIcc_of_le h]
    exact strict_segment hg hl hr hd h
  rw [uIcc_comm,uIcc_of_le h]
  rw [abs_sub_comm] at hd
  exact strict_segment hg hr hl hd h

#print axioms center_spacing
#print axioms site_spacing
#print axioms gaussian_separation
end AppendixB
