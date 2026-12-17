import FPostAlgebra
import FPostWeight

/-! Regularity for the integration by parts argument. A continuous function
decaying faster than every power is integrable on the line. The class of
continuous multipliers preserving this decay is closed under averaging
against continuous posterior probabilities. -/
noncomputable section
namespace AppendixF.Post
open MeasureTheory Filter Topology AppendixA AppendixE AppendixE.Fit
set_option maxHeartbeats 1600000

theorem flat_integrable {w : ℝ → ℝ} (hc : Continuous w) (h : Flat w) :
    Integrable w volume := by
  let H := fun x : ℝ => w x * (1+x^2)
  have hH : Continuous H := hc.mul (continuous_const.add (continuous_id'.pow 2))
  have hlim : Tendsto H (cocompact ℝ) (𝓝 0) :=
    (((Fit.Mod.const 1).add (Fit.Mod.id.pow 2)) w h).vanish
  have hsmall : ∀ᶠ x in cocompact ℝ, ‖H x‖ < 1 :=
    hlim.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨K,hK,hoff⟩ := mem_cocompact.mp hsmall
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  refine ((integrable_inv_one_add_sq).const_mul (max b 1)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  have hbound : ‖H x‖ ≤ max b 1 := by
    by_cases hx : x ∈ K
    · exact le_max_of_le_left (hb _ hx)
    · exact le_max_of_le_right (show ‖H x‖ < 1 from hoff hx).le
  dsimp only [H] at hbound
  rw [norm_mul,Real.norm_eq_abs (1+x^2), abs_of_pos (by positivity)] at hbound
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hbound

structure Good (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  growth : Multiplier f

structure Nice (f : ℝ → ℝ) : Prop extends Good f where
  diff : Differentiable ℝ f
  der : Good (deriv f)

namespace Good
variable {f h w : ℝ → ℝ}
theorem const (a : ℝ) : Good (fun _ => a) := ⟨continuous_const,Multiplier.of_mod (Fit.Mod.const a)⟩
theorem id : Good (fun x => x) := ⟨continuous_id',Multiplier.of_mod Fit.Mod.id⟩
theorem add (hf : Good f) (hh : Good h) : Good (fun x => f x + h x) :=
  ⟨hf.cont.add hh.cont,hf.growth.add hh.growth⟩
theorem sub (hf : Good f) (hh : Good h) : Good (fun x => f x - h x) :=
  ⟨hf.cont.sub hh.cont,hf.growth.sub hh.growth⟩
theorem mul (hf : Good f) (hh : Good h) : Good (fun x => f x * h x) :=
  ⟨hf.cont.mul hh.cont,hf.growth.mul hh.growth⟩
theorem pow (hf : Good f) (n : ℕ) : Good (fun x => f x ^ n) :=
  ⟨hf.cont.pow n,hf.growth.pow n⟩

theorem sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ} (hf : ∀ i, Good (F i)) :
    Good (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem int (hf : Good f) (hc : Continuous w) (hw : Rapid w) :
    Integrable (fun y => w y * f y) volume :=
  flat_integrable (hc.mul hf.cont) (hf.growth w hw).flat
end Good

theorem flat_sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ} (hf : ∀ i, Rapid (F i)) :
    Rapid (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a n
    simp only [Finset.sum_empty,zero_mul,mul_zero]
    exact tendsto_const_nhds
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem shift_dphi (a y : ℝ) :
    HasDerivAt (fun x => phi (x - a)) (-(y-a)*phi (y-a)) y :=
  ((Free.dphi _).comp y ((hasDerivAt_id' y).sub_const a)).congr_deriv (mul_one _)

theorem shift_cont (a : ℝ) : Continuous (fun y => phi (y-a)) :=
  continuous_iff_continuousAt.mpr fun y => (shift_dphi a y).continuousAt

variable {ι : Type*} [Fintype ι] (m s : ι → ℝ)

theorem p_flat : Rapid (p m s) :=
  flat_sum Finset.univ (fun i => (Rapid.shift (s i)).scale (m i))

theorem p_cont : Continuous (p m s) :=
  continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (shift_cont (s i))

variable [Nonempty ι] (hm : ∀ i, 0 < m i)
include hm

theorem pi_good (i : ι) : Good (πw m s i) :=
  ⟨(continuous_const.mul (shift_cont (s i))).div (p_cont m s)
    (fun y => (pos m s hm y).ne'), Multiplier.of_mod (Fit.Mod.unit (fun y => (pi_pos m s hm i y).le)
    (pi_le m s hm i))⟩

theorem T_good {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) : Good (T m s f) := by
  rw [show T m s f = _ from funext (T_sum m s f)]
  exact Good.sum Finset.univ fun i => (pi_good m s hm i).mul (hf i)

theorem var_good {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) : Good (Var m s f) :=
  (T_good m s hm (fun i => (hf i).pow 2)).sub ((T_good m s hm hf).pow 2)

theorem g_nice : Nice (g m s) := by
  refine ⟨T_good m s hm (fun i => Good.const (s i)), fun y => (dg m s hm y).differentiableAt, ?_⟩
  rw [show deriv (g m s) = _ from funext (fun y => (dg m s hm y).deriv)]
  exact var_good m s hm (fun i => Good.const (s i))

omit [Fintype ι] [Nonempty ι] hm in
theorem C_good {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) (i : ι) : Good (C s f i) :=
  ((Good.id.sub (Good.const (s i))).mul (hf i).toGood).sub (hf i).der

theorem T_nice {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) : Nice (T m s f) := by
  have h y := dT m s hm f y (fun i => (hf i).diff y)
  have ht := T_good m s hm (fun i => (hf i).toGood)
  refine ⟨ht,fun y => (h y).differentiableAt,?_⟩
  rw [show deriv (T m s f) = _ from funext (fun y => (h y).deriv)]
  exact ((Good.id.sub (g_nice m s hm).toGood).mul ht).sub (T_good m s hm (C_good s hf))

#print axioms T_nice
#print axioms flat_integrable
end AppendixF.Post
