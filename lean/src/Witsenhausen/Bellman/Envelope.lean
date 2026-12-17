import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The pointwise comparison between sites, including both unbounded components.
A witness is required only when neither the cap nor a local estimate already
applies. The witnesses can depend on the state without a measurable selection.
-/

open MeasureTheory

namespace Bellman

noncomputable section

/-- Rates in the continuous Bellman comparison. -/
structure Rates where
  a : ℝ
  c : ℝ
  cap : ℝ
  lam : ℝ
  a_pos : 0 < a
  c_pos : 0 < c
  c_lt_cap : c < cap
  lam_pos : 0 < lam
  slope : 4 * a * (cap - c) ≤ lam ^ 2

/-- The larger of the individual risk floor and the sum of the two affine bounds. -/
def gapFloor (r : Rates) (u v R S : ℝ) : ℝ :=
  max r.c (2*r.c + r.lam*(R + S - (v - u)))

def gapShift (r : Rates) (u v R S : ℝ) : ℝ :=
  (gapFloor r u v R S - r.c) / r.lam

def gapInterval (r : Rates) (u v R S : ℝ) : Set ℝ :=
  Set.Icc (u + R - gapShift r u v R S) (v - S + gapShift r u v R S)

/-- The quadratic distance cost clipped at the common cap. -/
def clippedCost (r : Rates) (m : ℝ) (J : Set ℝ) (x : ℝ) : ℝ :=
  min r.cap (m + r.a * Metric.infDist x J ^ 2)

def gapBound (r : Rates) (u v R S hu hv x : ℝ) : ℝ :=
  min hu (min hv (clippedCost r (gapFloor r u v R S) (gapInterval r u v R S) x))

def leftBound (r : Rates) (v S hv x : ℝ) : ℝ :=
  min hv (clippedCost r r.c (Set.Iic (v - S)) x)

def rightBound (r : Rates) (u R hu x : ℝ) : ℝ :=
  min hu (clippedCost r r.c (Set.Ici (u + R)) x)

theorem gapFloor_ge (r : Rates) (u v R S : ℝ) : r.c ≤ gapFloor r u v R S :=
  le_max_left _ _

theorem gapFloor_ge_sum (r : Rates) (u v R S : ℝ) :
    2*r.c + r.lam*(R + S - (v - u)) ≤ gapFloor r u v R S :=
  le_max_right _ _

theorem gapShift_mul (r : Rates) (u v R S : ℝ) :
    r.lam * gapShift r u v R S = gapFloor r u v R S - r.c :=
  mul_div_cancel₀ _ r.lam_pos.ne'

theorem gapInterval_nonempty (r : Rates) (u v R S : ℝ) :
    (gapInterval r u v R S).Nonempty := by
  unfold gapInterval
  apply Set.nonempty_Icc.mpr
  apply le_of_mul_le_mul_left _ r.lam_pos
  linarith only [gapShift_mul r u v R S, gapFloor_ge_sum r u v R S,
    gapFloor_ge r u v R S, r.c_pos]

/-- A low value forces the distance to stay on the quadratic part of the
infimum of a quadratic and a linear distance penalty. -/
theorem capped_quadratic_le {r : Rates} {m D δ t H : ℝ}
    (hm : r.c ≤ m) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (htri : t ≤ D + δ)
    (hcost : m + r.a * D^2 + r.lam * δ ≤ H) (hcap : H < r.cap) :
    m + r.a * t^2 ≤ H := by
  have ha := r.a_pos
  have hstep : 2 * r.a * (D + δ) ≤ r.lam := by
    have hbudget : r.a * D^2 + r.lam * δ ≤ r.cap - r.c := by
      linarith only [hm, hcost, hcap]
    have hscale := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 4*r.a by positivity)
    apply le_of_mul_le_mul_left _ r.lam_pos
    linarith only [hscale, r.slope, sq_nonneg (2*r.a*D - r.lam)]
  have hdist := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htri 2) ha.le
  linarith only [hdist, hcost, mul_le_mul_of_nonneg_right hstep hδ,
    mul_nonneg ha.le (sq_nonneg δ)]

/-- The triangle inequality gives the same estimate for a closed interval
or either half-line. -/
theorem clippedCost_le {r : Rates} {m x H : ℝ} {J : Set ℝ}
    (hm : r.c ≤ m)
    (h : H < r.cap → ∃ s e : ℝ, H = r.a*(x-s)^2 + e ∧
      m + r.lam * Metric.infDist s J ≤ e) :
    clippedCost r m J x ≤ H := by
  rcases le_or_gt r.cap H with hcap | hcap
  · exact min_le_of_left_le hcap
  obtain ⟨s, e, heq, he⟩ := h hcap
  have htri : Metric.infDist x J ≤ |x - s| + Metric.infDist s J := by
    rw [add_comm, ← Real.dist_eq]
    exact Metric.infDist_le_infDist_add_dist
  apply min_le_of_right_le
  apply capped_quadratic_le hm Metric.infDist_nonneg Metric.infDist_nonneg htri _ hcap
  rw [sq_abs, heq]
  linarith only [he]

private theorem intervalRisk {r : Rates} {L U m s e : ℝ} (hLU : L ≤ U)
    (hm : m ≤ e) (hL : m + r.lam * (L-s) ≤ e) (hU : m + r.lam * (s-U) ≤ e) :
    m + r.lam * Metric.infDist s (Set.Icc L U) ≤ e := by
  rcases lt_or_ge s L with hs | hs
  · have hd := Metric.infDist_le_dist_of_mem (x := s) (Set.left_mem_Icc.mpr hLU)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.le), neg_sub] at hd
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hd r.lam_pos.le) m) hL
  rcases le_or_gt s U with ht | ht
  · rw [Metric.infDist_zero_of_mem (show s ∈ Set.Icc L U from ⟨hs, ht⟩),
      mul_zero, add_zero]
    exact hm
  have hd := Metric.infDist_le_dist_of_mem (x := s) (Set.right_mem_Icc.mpr hLU)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.le)] at hd
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hd r.lam_pos.le) m) hU

/-- Each projection pays for exceeding one endpoint, and their sum pays
for the constant floor, including when the two radii overlap. -/
theorem gapRisk {r : Rates} {u v R S s e pl pr : ℝ}
    (hus : u ≤ s) (hsv : s ≤ v) (hc : r.c ≤ e)
    (hpl : 0 ≤ pl) (hpr : 0 ≤ pr) (htot : pl + pr ≤ e)
    (hl : r.c + r.lam*(R - |s-u|) ≤ pl) (hr : r.c + r.lam*(S - |s-v|) ≤ pr) :
    gapFloor r u v R S + r.lam * Metric.infDist s (gapInterval r u v R S) ≤ e := by
  rw [abs_of_nonneg (sub_nonneg.mpr hus)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hsv)] at hr
  have hb := gapShift_mul r u v R S
  apply intervalRisk (Set.nonempty_Icc.mp (gapInterval_nonempty r u v R S))
  · exact max_le hc (by linarith only [hl, hr, htot])
  · linarith only [hb, hl, htot, hpr]
  · linarith only [hb, hr, htot, hpl]

theorem gapBound_le {r : Rates} {u v R S hu hv x H : ℝ}
    (h : H < r.cap → H < hu → H < hv → ∃ s e pl pr : ℝ,
      u ≤ s ∧ s ≤ v ∧ H = r.a*(x-s)^2 + e ∧ r.c ≤ e ∧
      0 ≤ pl ∧ 0 ≤ pr ∧ pl + pr ≤ e ∧
      r.c + r.lam*(R - |s-u|) ≤ pl ∧ r.c + r.lam*(S - |s-v|) ≤ pr) :
    gapBound r u v R S hu hv x ≤ H := by
  rcases le_or_gt hu H with hlu | hlu
  · exact min_le_of_left_le hlu
  apply min_le_of_right_le
  rcases le_or_gt hv H with hlv | hlv
  · exact min_le_of_left_le hlv
  apply min_le_of_right_le
  apply clippedCost_le (gapFloor_ge r u v R S)
  intro hcap
  obtain ⟨s, e, pl, pr, hus, hsv, heq, hc, hpl, hpr, htot, hl, hr⟩ := h hcap hlu hlv
  exact ⟨s, e, heq, gapRisk hus hsv hc hpl hpr htot hl hr⟩

theorem leftBound_le {r : Rates} {v S hv x H : ℝ}
    (h : H < r.cap → H < hv → ∃ s e p : ℝ,
      s ≤ v ∧ H = r.a*(x-s)^2 + e ∧ r.c ≤ e ∧
      0 ≤ p ∧ p ≤ e ∧ r.c + r.lam*(S - |s-v|) ≤ p) :
    leftBound r v S hv x ≤ H := by
  rcases le_or_gt hv H with hlv | hlv
  · exact min_le_of_left_le hlv
  apply min_le_of_right_le
  apply clippedCost_le le_rfl
  intro hcap
  obtain ⟨s, e, p, hsv, heq, hc, _, hp, hr⟩ := h hcap hlv
  refine ⟨s, e, heq, ?_⟩
  rcases le_or_gt s (v - S) with hs | hs
  · rw [Metric.infDist_zero_of_mem (show s ∈ Set.Iic (v - S) from hs),
      mul_zero, add_zero]
    exact hc
  have hd := Metric.infDist_le_dist_of_mem (x := s) (Set.self_mem_Iic (a := v - S))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.le)] at hd
  rw [abs_of_nonpos (sub_nonpos.mpr hsv)] at hr
  linarith only [hp, hr, mul_le_mul_of_nonneg_left hd r.lam_pos.le]

theorem rightBound_le {r : Rates} {u R hu x H : ℝ}
    (h : H < r.cap → H < hu → ∃ s e p : ℝ,
      u ≤ s ∧ H = r.a*(x-s)^2 + e ∧ r.c ≤ e ∧
      0 ≤ p ∧ p ≤ e ∧ r.c + r.lam*(R - |s-u|) ≤ p) :
    rightBound r u R hu x ≤ H := by
  rcases le_or_gt hu H with hlu | hlu
  · exact min_le_of_left_le hlu
  apply min_le_of_right_le
  apply clippedCost_le le_rfl
  intro hcap
  obtain ⟨s, e, p, hus, heq, hc, _, hp, hl⟩ := h hcap hlu
  refine ⟨s, e, heq, ?_⟩
  rcases le_or_gt (u + R) s with hs | hs
  · rw [Metric.infDist_zero_of_mem (show s ∈ Set.Ici (u + R) from hs),
      mul_zero, add_zero]
    exact hc
  have hd := Metric.infDist_le_dist_of_mem (x := s) (Set.self_mem_Ici (a := u + R))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.le)] at hd
  rw [abs_of_nonneg (sub_nonneg.mpr hus)] at hl
  linarith only [hp, hl, mul_le_mul_of_nonneg_left hd r.lam_pos.le]

theorem emptyBound_le {r : Rates} {x H : ℝ}
    (h : H < r.cap → ∃ s e : ℝ, H = r.a*(x-s)^2 + e ∧ r.c ≤ e) :
    r.c ≤ H := by
  rcases le_or_gt r.cap H with hc | hc
  · exact r.c_lt_cap.le.trans hc
  obtain ⟨s, e, heq, he⟩ := h hc
  rw [heq]
  exact he.trans (le_add_of_nonneg_left (mul_nonneg r.a_pos.le (sq_nonneg _)))

/-- A bounded continuous distance cost is integrable for any finite state law,
without a moment assumption. -/
theorem clippedCost_integrable (r : Rates) {m : ℝ} (hm : r.c ≤ m) (J : Set ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (clippedCost r m J) μ := by
  have hcont : Continuous (clippedCost r m J) :=
    continuous_const.min (continuous_const.add
      (continuous_const.mul ((Metric.continuous_infDist_pt J).pow 2)))
  refine (integrable_const r.cap).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hpos : 0 ≤ clippedCost r m J x :=
    le_min (r.c_pos.le.trans r.c_lt_cap.le)
      (add_nonneg (r.c_pos.le.trans hm) (mul_nonneg r.a_pos.le (sq_nonneg _)))
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact min_le_left _ _

theorem gapBound_integrable (r : Rates) (u v R S : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {hu hv : ℝ → ℝ}
    (iu : Integrable hu μ) (iv : Integrable hv μ) :
    Integrable (fun x => gapBound r u v R S (hu x) (hv x) x) μ :=
  iu.inf (iv.inf (clippedCost_integrable r (gapFloor_ge r u v R S) (gapInterval r u v R S)))

theorem leftBound_integrable (r : Rates) (v S : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {hv : ℝ → ℝ} (iv : Integrable hv μ) :
    Integrable (fun x => leftBound r v S (hv x) x) μ :=
  iv.inf (clippedCost_integrable r le_rfl (Set.Iic (v - S)))

theorem rightBound_integrable (r : Rates) (u R : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {hu : ℝ → ℝ} (iu : Integrable hu μ) :
    Integrable (fun x => rightBound r u R (hu x) x) μ :=
  iu.inf (clippedCost_integrable r le_rfl (Set.Ici (u + R)))

/-! The simplified gap rule when twice the risk floor is at least the cap. -/

def simpleGapBound (r : Rates) (u v R S hu hv x : ℝ) : ℝ :=
  min hu (min hv (if v-u ≤ R+S+(2*r.c-r.cap)/r.lam then r.cap
    else clippedCost r r.c (Set.Icc (u + R) (v - S)) x))

theorem gapBound_short {r : Rates} {u v R S hu hv x : ℝ}
    (hd : v-u ≤ R+S+(2*r.c-r.cap)/r.lam) :
    gapBound r u v R S hu hv x = min hu (min hv r.cap) := by
  have h : v-u-(R+S) ≤ (2*r.c-r.cap)/r.lam := sub_le_iff_le_add'.mpr hd
  have hm : r.cap ≤ gapFloor r u v R S := by
    linarith only [(le_div_iff₀ r.lam_pos).mp h, gapFloor_ge_sum r u v R S]
  unfold gapBound clippedCost
  rw [min_eq_left (hm.trans (le_add_of_nonneg_right
    (mul_nonneg r.a_pos.le (sq_nonneg (Metric.infDist x (gapInterval r u v R S))))))]

/-- Dropping the summed lower bound decreases the price whenever the interval
with unshifted endpoints is nonempty. Project onto the shifted interval to
obtain the comparison witness. -/
theorem gapBound_unshifted_le {r : Rates} {u v R S hu hv x : ℝ}
    (hd : u + R ≤ v - S) :
    min hu (min hv (clippedCost r r.c (Set.Icc (u + R) (v - S)) x)) ≤
      gapBound r u v R S hu hv x := by
  apply min_le_min_left
  apply min_le_min_left
  apply clippedCost_le le_rfl
  intro hcap
  obtain ⟨s, hs, heq⟩ := isCompact_Icc.exists_infDist_eq_dist
    (gapInterval_nonempty r u v R S) x
  refine ⟨s, gapFloor r u v R S, ?_, ?_⟩
  · unfold clippedCost at hcap ⊢
    have hlt := (min_lt_iff.mp hcap).resolve_left (lt_irrefl _)
    rw [min_eq_right hlt.le, gapInterval, heq, Real.dist_eq, sq_abs, add_comm]
  · have hb := gapShift_mul r u v R S
    apply intervalRisk hd (gapFloor_ge r u v R S)
    · linarith only [hb, mul_le_mul_of_nonneg_left hs.1 r.lam_pos.le]
    · linarith only [hb, mul_le_mul_of_nonneg_left hs.2 r.lam_pos.le]

theorem simpleGapBound_le {r : Rates} {u v R S hu hv x : ℝ}
    (h : r.cap ≤ 2*r.c) :
    simpleGapBound r u v R S hu hv x ≤ gapBound r u v R S hu hv x := by
  unfold simpleGapBound
  split
  next hd => exact (gapBound_short hd).ge
  next hd =>
    apply gapBound_unshifted_le
    linarith only [hd, div_nonneg (sub_nonneg.mpr h) r.lam_pos.le]

theorem simpleGapBound_integrable (r : Rates) (u v R S : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {hu hv : ℝ → ℝ}
    (iu : Integrable hu μ) (iv : Integrable hv μ) :
    Integrable (fun x => simpleGapBound r u v R S (hu x) (hv x) x) μ := by
  by_cases hd : v-u ≤ R+S+(2*r.c-r.cap)/r.lam
  · simp only [simpleGapBound, ite_eq_left hd]
    exact iu.inf (iv.inf (integrable_const r.cap))
  · simp only [simpleGapBound, ite_eq_right hd]
    exact iu.inf (iv.inf (clippedCost_integrable r le_rfl (Set.Icc (u + R) (v - S))))

end

end Bellman
