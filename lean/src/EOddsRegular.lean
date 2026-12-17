import EOddsPath
import EPrice

/-! A globally differentiable extension of the quantile for the local
rank-two representation. It agrees with the physical quantile on
the required compact set, including an open neighborhood of every cut. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology AppendixD.Force Rank
set_option maxHeartbeats 2000000

def box (x : ℝ) := max (G (-50)) (min (G 50) x)
def slope (x : ℝ) := (γ (End.quantile G (box x)))⁻¹
def T (x : ℝ) := -50 + ∫ y in G (-50)..x, slope y

theorem slope_cont : Continuous slope := by
  have hc : Continuous box := by unfold box; fun_prop
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h₁ : box x ∈ uIcc (G (-50)) (G 50) := by
    rw [uIcc_of_le (stateLaw.strict.monotone (by norm_num))]
    exact ⟨le_max_left _ _,max_le (stateLaw.strict.monotone (by norm_num)) (min_le_left _ _)⟩
  have h₂ := stateLaw.inv_deriv (stateLaw.has_mass h₁).1
  exact (gammaCont.continuousAt.comp (h₂.continuousAt.comp hc.continuousAt)).inv₀ (gamma_pos _).ne'

theorem T_deriv (x : ℝ) : HasDerivAt T (slope x) x :=
  (intervalIntegral.integral_hasDerivAt_right (slope_cont.intervalIntegrable _ _)
    slope_cont.stronglyMeasurable.stronglyMeasurableAtFilter slope_cont.continuousAt).const_add _

theorem T_cont : Continuous T := continuous_iff_continuousAt.mpr fun _ => (T_deriv _).continuousAt

theorem slope_eq {x : ℝ} (hx : x ∈ Icc (-50:ℝ) 50) : slope (G x) = (γ x)⁻¹ := by
  rw [slope,box,min_eq_right (stateLaw.strict.monotone hx.2),
    max_eq_right (stateLaw.strict.monotone hx.1),stateLaw.inv]

theorem T_eq {x : ℝ} (hx : x ∈ Icc (-50:ℝ) 50) : T (G x) = x := by
  have he : ∀ y ∈ uIcc (-50) x, HasDerivAt (T ∘ G) 1 y := by
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    exact ((T_deriv _).comp y (stateLaw.derivative y)).congr_deriv (by
      rw [slope_eq ⟨hy.1,hy.2.trans hx.2⟩,inv_mul_cancel₀ (gamma_pos _).ne'])
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt he (intervalIntegrable_const)
  rw [intervalIntegral.integral_const,smul_eq_mul,Function.comp_apply,Function.comp_apply,
     show T (G (-50)) = -50 by simp [T]] at hh
  linarith only [hh]

theorem Tevent {x : ℝ} (hx : x ∈ Ioo (-50:ℝ) 50) :
    ∀ᶠ y in 𝓝 (G x), G (T y) = y ∧ T y = End.quantile G y ∧ T y ∈ Ioo (-50) 50 := by
  filter_upwards [Ioo_mem_nhds (stateLaw.strict hx.1) (stateLaw.strict hx.2)] with y hy
  obtain ⟨he,_⟩ := stateLaw.has_mass (mem_uIcc_of_le hy.1.le hy.2.le)
  have hb : End.quantile G y ∈ Ioo (-50:ℝ) 50 :=
    ⟨stateLaw.strict.lt_iff_lt.mp (hy.1.trans_eq he.symm),stateLaw.strict.lt_iff_lt.mp (he.trans_lt hy.2)⟩
  have ht := T_eq (Ioo_subset_Icc_self hb)
  rw [he] at ht
  exact ⟨by rw [ht,he],ht,by rw [ht];exact hb⟩

theorem wide {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (i : Fin 3) :
    c i ∈ Ioo (-50:ℝ) 50 := by
  have hm := he.1.within.mean
  have hd := he.1.within.gap
  unfold Edge.d at hd
  fin_cases i
  · have hh : c 0 ∈ Icc (e.z-4.4) (e.z-1.90) := hc 0
    change c 0 ∈ _
    constructor <;> linarith only [hm.1,hm.2,hh.1,hh.2]
  · change c 1 ∈ _
    have hm' := hc.middle.2
    unfold Edge.mid Edge.d at hm'
    constructor <;> linarith only [hc.middle.1,hm',hm.2,hd.2]
  have hh : c 2 ∈ Icc (e.w+2.16) (e.w+4.81) := hc 2
  change c 2 ∈ _
  constructor <;> linarith only [hm.1,hm.2,hd.1,hd.2,hh.1,hh.2]

theorem variable_integral {a b : ℝ} (ha : a ∈ Icc (-50:ℝ) 50) (hb : b ∈ Icc (-50:ℝ) 50)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in G a..G b, f (T x)) = ∫ y in a..b, f y*γ y := by
  let r := fun x => ∫ y in G a..x, f (T y)
  have hr : Continuous (fun y => f (T y)) := hf.comp T_cont
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (r ∘ G) (f x*γ x) x := by
    intro x hx
    rw [uIcc] at hx
    have ht := T_eq (show x ∈ Icc (-50:ℝ) 50 from
      ⟨(le_min ha.1 hb.1).trans hx.1,hx.2.trans (max_le ha.2 hb.2)⟩)
    have h₁ : HasDerivAt r (f (T (G x))) (G x) :=
      intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
        hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
    rw [ht] at h₁
    exact h₁.comp x (stateLaw.derivative x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hf.mul gammaCont).intervalIntegrable _ _)]
  simp [r]

#print axioms variable_integral
end AppendixE.Odds.Arc
