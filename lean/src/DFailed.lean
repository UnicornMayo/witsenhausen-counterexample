import DOutward
import BComponents

/-! An exact stopping bound from the nearest low-risk component.
Only minimizing actions are used, with no regularity assumption on the policy. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Real Set
set_option maxHeartbeats 1200000
variable {g : ℝ → ℝ} {v y z X q s t m : ℝ}

theorem low_center (hg : Estimator g) (hv : risk g v < 0.17) :
    ∃ m, Accurate g m ∧ |v-m| < 0.59 := by
  have hv' : v ∈ low g := show risk g v ≤ 0.34 by linarith
  have hmem : v ∈ component g v := mem_connectedComponentIn hv'
  obtain ⟨m,⟨hm,hmin⟩,_⟩ := component_center hg (show risk g v ≤ 0.34 from hv')
  have hc : Center g m := ⟨component_low hm,by rwa [← component_eq_at hm]⟩
  have hstat := ((center_iff_stationary hg).mp hc).2
  have hp : risk g m ≤ 0.17 := (hmin hmem).trans hv.le
  have hd := abs_lt.mp (component_diameter hg hmem hm)
  refine ⟨m,⟨hstat,hp⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · by_contra! h
    have hh := risk_above (reflect_estimator hg) (m:=-m) (s:=-v)
      (by rw [reflect_slope,hstat,neg_zero]) (by rwa [reflect_risk]) (by linarith) (by linarith)
    rw [reflect_risk] at hh
    exact hv.not_ge hh.le
  by_contra! h
  exact hv.not_ge (risk_above hg hstat hp h (by linarith)).le

def Eligible (g : ℝ → ℝ) (y m : ℝ) := y < m ∧ m-y ≤ 8.06 ∧ Accurate g m

theorem failed_step (hg : Estimator g) (hy : Accurate g y) (hz : z-y < 0.035)
    (hs : ¬ ∃ m, Eligible g y m) (hx : y ≤ X) (ha : Minimum g X v)
    (hd : 4.03 < v-y) (hr : risk g v < 0.17) :
    0.04 * (max 0 (7.93-(X-z)))^2 ≤ cost g X v := by
  obtain ⟨m,hm,hnear⟩ := low_center hg hr
  have hlo : y < m := by linarith [(abs_lt.mp hnear).2]
  have hhi : y+806/100 < m := by
    by_contra! h
    exact hs ⟨m,hlo,by linarith,hm⟩
  have hb := movement hg hm.stat hnear.le (x:=X)
  have hq : min (max 0 (m-X)) (44/10) ≤ min |X-m| 4.75 := by
    exact min_le_min (max_le (abs_nonneg _) (by linarith [neg_le_abs (X-m)])) (by norm_num)
  have hd' := pow_le_pow_left₀ (le_min (le_max_left ..) (by norm_num)) hq 2
  have ht := ha y
  have hc : 0 ≤ cost g X v := by
    unfold cost
    exact add_nonneg (by positivity) (risk_nonneg _ _)
  let W := √(25 * cost g X v)
  have hw : W^2 = 25 * cost g X v := sq_sqrt (by positivity)
  have hh : W^2 ≤ 425/100+(X-y)^2 := by
    rw [hw]
    unfold cost at ht ⊢
    linarith only [ht,hy.low]
  have hj := Radii.failed (W:=W) hhi (by linarith : z-y < 35/1000) hx (sqrt_nonneg _)
    hh (by linarith only [hw,hb,hd'])
  rw [show (7.93:ℝ)=793/100 by norm_num]
  linarith only [hj,hw]

theorem Departure.stop (h : Departure g y q s t) (hfar : 4.03 < t-y)
    (hz : z-y < 0.035) (hs : z < 17 → ¬ ∃ m, Eligible g y m) (hx : q < X)
    (ha : Minimum g X v) : z+3.80 < v ∧
      (z < 17 → risk g v < 0.17 → 0.04*(max 0 (7.93-(X-z)))^2 ≤ cost g X v) := by
  have hd := h.after hx ha
  exact ⟨by linarith,fun hj hr => failed_step h.est h.center hz (hs hj)
    (by linarith [h.lower]) ha (by linarith) hr⟩
#print axioms failed_step
#print axioms Departure.stop
end AppendixD
