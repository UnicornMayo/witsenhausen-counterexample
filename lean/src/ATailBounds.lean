import ABase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
namespace AppendixA
open Real MeasureTheory Filter Topology Set
set_option maxHeartbeats 800000

/-- Local uniform separation from one is expressed on symmetric compact intervals. -/
structure TailMask (ρ : ℝ → ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ y, 0 ≤ ρ y
  away : ∀ r : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ y, |y| ≤ r → ε ≤ 1-ρ y

def QuadraticChange (b : ℝ → ℝ) := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), |b t-1| ≤ C*t^2

namespace Tail
variable {ρ b : ℝ → ℝ}
theorem gap (h : TailMask ρ) (y : ℝ) : 0 < 1-ρ y := by
  obtain ⟨_,he,hb⟩ := h.away |y|
  exact he.trans_le (hb _ le_rfl)

def rem (v : ℝ) := exp v - 1 - v
def shape (ρ b : ℝ → ℝ) (t y : ℝ) := (U t y)^2/denom ρ (b t) t y
def cap (t y : ℝ) := exp (2*t*|y|+1)
def Safe (ρ b : ℝ → ℝ) (t : ℝ) :=
    0 < t ∧ t ≤ 1 ∧ ∀ y, rem (t*y-t^2/2) + (1-ρ y) ≤ 2*denom ρ (b t) t y

theorem rem_pos (v : ℝ) : 0 ≤ rem v := by
  unfold rem; linarith [add_one_le_exp v]

theorem rem_floor (v : ℝ) : min 1 (v^2) ≤ 4*rem v := by
  unfold rem
  by_cases hv : -2 ≤ v
  · have h : (v/2+1)^2 ≤ exp v := by
      have hh := pow_le_pow_left₀ (by linarith : 0 ≤ v/2+1) (add_one_le_exp (v/2)) 2
      rwa [pow_two (exp _), ← exp_add, show v/2+v/2=v by ring] at hh
    linarith [min_le_right (1:ℝ) (v^2)]
  · linarith [exp_pos v,min_le_left (1:ℝ) (v^2)]

theorem safe (h : TailMask ρ) (hc : QuadraticChange b) : ∀ᶠ t in 𝓝[>] (0:ℝ), Safe ρ b t := by
  obtain ⟨C,hC,hb⟩ := hc
  obtain ⟨ε,he,hg⟩ := h.away (16*C)
  have ht : Tendsto (fun t : ℝ => 16*C*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => 16*C*t^2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [hb,self_mem_nhdsWithin, ht.eventually (gt_mem_nhds he),
    ht.eventually (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t hbt ht0 hte ht1 ht'
  change 0 < t at ht0
  change t < 1 at ht'
  change 16*C*t^2 < ε at hte
  change 16*C*t^2 < 1 at ht1
  refine ⟨ht0,ht'.le,fun y => ?_⟩
  have hh : 4*C*t^2 ≤ rem (t*y-t^2/2) + (1-ρ y) := by
    by_cases hy : |y| ≤ 16*C
    · linarith [hg _ hy, rem_pos (t*y-t^2/2), mul_nonneg (by linarith : 0 ≤ C) (sq_nonneg t)]
    have ht2 : t^2 ≤ t := by nlinarith
    have hv : 4*C*t ≤ |t*y-t^2/2| := by
      have h1 := abs_sub_le (t*y) (t*y-t^2/2) 0
      rw [sub_zero,sub_zero,show t*y-(t*y-t^2/2)=t^2/2 by ring,abs_of_nonneg (by positivity : 0 ≤ t^2/2),
          abs_mul,abs_of_pos ht0] at h1
      nlinarith [mul_lt_mul_of_pos_left (not_le.mp hy) ht0]
    have hh2 := pow_le_pow_left₀ (by nlinarith : 0 ≤ 4*C*t) hv 2
    rw [sq_abs] at hh2
    have hx : 16*C*t^2 ≤ min 1 ((t*y-t^2/2)^2) :=
      le_min ht1.le (by nlinarith [mul_nonneg (show 0 ≤ C^2-C by nlinarith) (sq_nonneg t)])
    linarith [rem_floor (t*y-t^2/2),gap h y]
  have hx : (b t-1)*ρ y ≤ C*t^2 :=
    (mul_le_mul_of_nonneg_right (abs_le.mp hbt).2 (h.nonneg y)).trans
      (mul_le_of_le_one_right (by exact mul_nonneg (by linarith) (sq_nonneg _)) (by linarith [gap h y]))
  unfold denom; unfold rem at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg t)]

theorem pos (h : TailMask ρ) {t : ℝ} (hs : Safe ρ b t) (y : ℝ) :
    0 < denom ρ (b t) t y := by
  linarith [hs.2.2 y,rem_pos (t*y-t^2/2),gap h y]

theorem nonneg (h : TailMask ρ) {t : ℝ} (hs : Safe ρ b t) (y : ℝ) :
    0 ≤ shape ρ b t y := div_nonneg (sq_nonneg _) (pos h hs y).le

theorem bounds (h : TailMask ρ) {t : ℝ} (hs : Safe ρ b t) (y : ℝ) :
    shape ρ b t y ≤ 32 * cap t y ∧
    shape ρ b t y ≤ 16 * t^2 * (y^2+1) * cap t y / (1-ρ y) := by
  let v := t*y-t^2/2
  have ht := hs.1
  have hu := hs.2.1
  have hc : 1 ≤ cap t y := one_le_exp_iff.mpr (by positivity)
  have hcap : 0 < cap t y := exp_pos _
  have hU : U t y ^ 2 ≤ 4 * min 1 (v^2) * cap t y := by
    by_cases hv : |v| ≤ 1
    · have hw := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le hv) 2
      rw [sq_abs,mul_pow,sq_abs] at hw
      have hmin : min 1 (v^2) = v^2 := min_eq_right (by nlinarith [sq_abs v,abs_nonneg v])
      rw [hmin]
      rw [show (4:ℝ) = 2^2 by norm_num]; exact le_trans hw (le_mul_of_one_le_right (by positivity) hc)
    · rw [min_eq_left (by nlinarith [sq_abs v] : 1 ≤ v^2)]
      have hp : exp (t*|y|+1/2) ≥ 1 := one_le_exp_iff.mpr (by positivity)
      have hx : |U t y| ≤ 2 * exp (t*|y|+1/2) := by
        have hle : exp v ≤ exp (t*|y|+1/2) := exp_le_exp.mpr (by
          unfold v; nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) ht.le])
        change |exp v-1| ≤ _
        exact abs_le.mpr ⟨by linarith [exp_pos v],by linarith⟩
      have hw := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs, mul_pow, pow_two (exp _), ← exp_add,show t*|y|+1/2+(t*|y|+1/2)=2*t*|y|+1 by ring] at hw
      unfold cap; linarith
  have hd := pos h hs y
  have hr : min 1 (v^2) ≤ 8*denom ρ (b t) t y := by
    have hh : rem v + (1-ρ y) ≤ 2*denom ρ (b t) t y := hs.2.2 y
    linarith [rem_floor v,gap h y]
  have hv : v^2 ≤ 2*t^2*(y^2+1) := by
    unfold v
    nlinarith [sq_nonneg (t*y+t^2/2),mul_nonneg (by nlinarith : 0 ≤ 1-t^2) (sq_nonneg t)]
  have hl : 1-ρ y ≤ 2*denom ρ (b t) t y := by linarith [hs.2.2 y,rem_pos (t*y-t^2/2)]
  unfold shape
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith only [hU, mul_le_mul_of_nonneg_right hr hcap.le]
  · apply (div_le_div_iff₀ hd (gap h y)).mpr
    have hv' : U t y ^2 ≤ 8*t^2*(y^2+1)*cap t y := by
      nlinarith only [hU, mul_le_mul_of_nonneg_right ((min_le_right 1 (v^2)).trans hv) hcap.le]
    nlinarith only [mul_le_mul_of_nonneg_right hv' (gap h y).le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*t^2*(y^2+1)*cap t y by positivity)]
end Tail
end AppendixA
