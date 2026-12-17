import DBranch

/-! Eliminate the last possible displacement by comparing the derivative
with the energy of the inward risk arc. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 1200000
variable {g : ℝ → ℝ} {y n q s t : ℝ}

def energy (g : ℝ → ℝ) (v : ℝ) := (AppendixA.slope g v)^2-2.062*risk g v+3*(risk g v)^2

theorem energy_deriv (hg : Estimator g) (v : ℝ) :
    HasDerivAt (energy g) (AppendixA.slope g v * (2*curve g v-2.062+6*risk g v)) v := by
  have hr := hg.risk_diff v
  exact ((((hg.slope_diff v).pow 2).sub (hr.const_mul 2.062)).add
    ((hr.pow 2).const_mul 3)).congr_deriv (by norm_num; ring)

theorem energy_test (hg : Estimator g) (hn : Accurate g n)
    (ht : t ≤ n) (hd : |t-n| < 0.59) (hp : risk g t < 0.30) :
    energy g n ≤ energy g t := by
  have hs := slope_increase hg hp (show risk g n < 0.30 by linarith [hn.low]) (by linarith)
  rw [uIcc_of_le ht] at hs
  have ha : AntitoneOn (energy g) (Icc t n) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun v _ => (energy_deriv hg v).continuousAt.continuousWithinAt
    · exact fun v _ => (energy_deriv hg v).differentiableAt.differentiableWithinAt
    intro v hv
    rw [(energy_deriv hg v).deriv]
    have hv' : v ∈ Icc t n := interior_subset hv
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact (hs.monotoneOn hv' (right_mem_Icc.mpr ht) hv'.2).trans hn.stat.le
    linarith only [(hg.curvature v (hg.int_curve v)).1]
  exact ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem recognition_energy (h : Departure g y q s t) (hn : Accurate g n)
    (hl : y < n) (hu : n-y ≤ 8.06) (hd : 4.03 < t-y) (hr : 0.212 < risk g t) :
    5.10 < t-y := by
  have ht := h.continues hn hl hu
  have hlo := hn.ub h.est h.new ht.inside.2.le
  have hb := energy_test h.est hn hlo ht.right.near ht.right.low
  unfold energy at hb
  rw [hn.stat] at hb
  have hp : 0.196^2 < (AppendixA.slope g t)^2 := by
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hn.low)
        (show 0 ≤ 2.062-3*(0.17+risk g n) by linarith [hn.low]),
      mul_nonneg (sub_nonneg.mpr hr.le) (show 0 ≤ 2.062-3*(0.212+risk g t)
        by linarith [ht.right.low])]
  have hs := h.new.first h.est
  have hneg : AppendixA.slope g t ≤ 0 := by
    rcases hlo.eq_or_lt with he|he
    · rw [he,hn.stat]
    have hm := slope_increase h.est ht.right.low (show risk g n < 0.30 by linarith [hn.low])
      (by linarith [ht.right.near]) left_mem_uIcc right_mem_uIcc he
    exact hm.le.trans hn.stat.le
  by_contra! hsmall
  have hcomp := h.new y
  unfold cost at hcomp
  have hupper : -0.196 < AppendixA.slope g t := by
    by_contra! hbad
    have hh : 0.196 ≤ 0.08*(t-q) := by linarith
    linarith only [hcomp,h.center.low,hr,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ t-y by linarith),
      mul_le_mul_of_nonneg_left hsmall (show 0 ≤ t-y by linarith),hsmall]
  nlinarith only [hp,hneg,hupper]

theorem recognition_jump (ht : 5.10 < t-y) (hs : s-y ≤ 0.047*(q-y))
    (hr : q-y ≤ 4.40) : 4.88 < t-s := by linarith
#print axioms recognition_energy
end AppendixD
