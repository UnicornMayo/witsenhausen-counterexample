import DOutward
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The inverse is defined by a local stationary equation, independently of
the sender's choice at a tie. Analyticity of Gaussian risk is the separate
upstream regularity input. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set Filter Topology
set_option maxHeartbeats 1300000
variable {g : ℝ → ℝ} {m n q s t x y L U : ℝ}

def station (g : ℝ → ℝ) (s : ℝ) := s+(25/2)*AppendixA.slope g s
def speed (g : ℝ → ℝ) (s : ℝ) := (1+(25/2)*curve g s)⁻¹
def good (g : ℝ → ℝ) (m : ℝ) := {s | |s-m| < 0.59 ∧ risk g s < 0.30}

def branch (g : ℝ → ℝ) (m : ℝ) := Function.invFunOn (station g) (good g m)
def analyticRisk (g : ℝ → ℝ) := ∀ s, AnalyticAt ℝ (risk g) s

theorem stationary_at (hg : Estimator g) (hs : Minimum g x s) : station g s = x := by
  unfold station
  linarith only [hs.first hg]

theorem station_deriv (hg : Estimator g) (s : ℝ) :
    HasDerivAt (station g) (1+(25/2)*curve g s) s :=
  (hasDerivAt_id' s).add ((hg.slope_diff s).const_mul _)

theorem slope_increase (hg : Estimator g) (ha : risk g s < 0.30) (hb : risk g t < 0.30)
    (hd : |s-t| ≤ 3.6) : StrictMonoOn (AppendixA.slope g) (uIcc s t) := by
  have hc := (gaussian_separation hg (by linarith) (by linarith) hd).convexOn
  apply strictMonoOn_of_deriv_pos hc.1 (fun v _ => (hg.slope_diff v).continuousAt.continuousWithinAt)
  intro v hv
  have hm : v ∈ segment ℝ s t := by rw [segment_eq_uIcc]; exact interior_subset hv
  have hr := (hc.le_max_of_mem_segment left_mem_uIcc right_mem_uIcc hm).trans_lt (max_lt ha hb)
  rw [(hg.slope_diff v).deriv]
  linarith only [hr,(hg.curvature v (hg.int_curve v)).1]

theorem station_strict (hg : Estimator g) (m : ℝ) : StrictMonoOn (station g) (good g m) := by
  intro s hs t ht h
  have hd : |s-t| ≤ 3.6 := by linarith [abs_sub_le s m t,abs_sub_comm m t,hs.1,ht.1]
  have he := slope_increase hg hs.2 ht.2 hd left_mem_uIcc right_mem_uIcc h
  unfold station
  linarith

theorem inverse_at (hg : Estimator g) (hs : s ∈ good g m) :
    branch g m (station g s) = s :=
  (station_strict hg m).injOn.leftInvOn_invFunOn hs

theorem Short.value (hs : Short g m x s) (hg : Estimator g) : branch g m x = s := by
  rw [← stationary_at hg hs.best]
  exact inverse_at hg ⟨hs.near,hs.low⟩

theorem good_open (hg : Estimator g) (m : ℝ) : IsOpen (good g m) := by
  have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr
    fun v => (hg.risk_diff v).continuousAt
  exact (isOpen_lt (by fun_prop : Continuous fun s => |s-m|) continuous_const).inter
    (isOpen_lt hr continuous_const)

theorem station_analytic (hg : Estimator g) (ha : analyticRisk g) (s : ℝ) :
    AnalyticAt ℝ (station g) s := by
  have h : AppendixA.slope g = deriv (risk g) := funext fun v => (hg.risk_diff v).deriv.symm
  unfold station
  rw [h]
  exact analyticAt_id.add (analyticAt_const.mul (ha s).deriv)

theorem Short.smooth (hs : Short g m x s) (hg : Estimator g) (ha : analyticRisk g) :
    AnalyticAt ℝ (branch g m) x ∧ HasDerivAt (branch g m) (speed g s) x ∧
      0 < speed g s ∧ (risk g s < 0.27 → speed g s < 0.266) := by
  have hn : 0 < 1+(25/2)*curve g s := by
    linarith only [hs.low,(hg.curvature s (hg.int_curve s)).1]
  have hh := station_analytic hg ha s
  have he := (station_deriv hg s).deriv
  have hd : deriv (station g) s ≠ 0 := by rw [he]; exact hn.ne'
  have hl : ∀ᶠ v in 𝓝 s, branch g m (station g v) = v :=
    (good_open hg m |>.eventually_mem (show s ∈ good g m from ⟨hs.near,hs.low⟩)).mono
      fun _ hv => inverse_at hg hv
  have hb := (hh.hasStrictDerivAt.to_local_left_inverse hd hl).hasDerivAt
  rw [stationary_at hg hs.best,he] at hb
  refine ⟨?_,hb,inv_pos.mpr hn,?_⟩
  · rw [← stationary_at hg hs.best,← analyticAt_comp_iff_of_deriv_ne_zero hh hd]
    exact analyticAt_id.congr (hl.mono fun _ hv => hv.symm)
  intro h
  unfold speed
  rw [inv_lt_iff_one_lt_mul₀ hn]
  linarith only [h,(hg.curvature s (hg.int_curve s)).1]

structure Arc (g : ℝ → ℝ) (m L U : ℝ) : Prop where
  est : Estimator g
  center : Accurate g m
  left : L < m
  right : m < U
  short : ∀ x ∈ Icc L U, Short g m x (branch g m x)

namespace Arc
variable (h : Arc g m L U)
include h
theorem fixed : branch g m m = m :=
  h.center.fixed h.est (h.short m ⟨h.left.le,h.right.le⟩).best

theorem strict : StrictMonoOn (branch g m) (Icc L U) :=
  fun _ ha _ hb hab => action_order h.est (h.short _ ha).best (h.short _ hb).best hab

theorem derivative (ha : analyticRisk g) (hx : x ∈ Icc L U) :
    HasDerivAt (branch g m) (speed g (branch g m x)) x :=
  ((h.short _ hx).smooth h.est ha).2.1

theorem analytic (ha : analyticRisk g) : AnalyticOnNhd ℝ (branch g m) (Icc L U) :=
  fun _ hx => ((h.short _ hx).smooth h.est ha).1

theorem continuous (ha : analyticRisk g) : ContinuousOn (branch g m) (Icc L U) :=
  fun _ hx => (h.derivative ha hx).continuousAt.continuousWithinAt
end Arc
#print axioms Short.smooth
#print axioms Arc.analytic
end AppendixD
