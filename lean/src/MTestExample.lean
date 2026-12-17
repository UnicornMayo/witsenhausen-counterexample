import MTestData

/-! Closure is necessary in Theorem 4.1. A normalized estimator supported
on a shrinking interval has risk one at zero. Its second weighted risk
approaches one, while every admissible estimator with the first risk one
has second risk strictly less than one. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA Filter Real Set Topology
set_option maxHeartbeats 1200000

namespace Obstruction

def ρ (y : ℝ) := exp (-(y^2))

def pairs : Set (ℝ × ℝ) :=
  {v | ∃ g : ℝ → ℝ, Estimator g ∧
    v = (weighted (fun _ => 1) g 0, weighted ρ g 0)}

lemma pos (x : ℝ) : 0 < ρ x := exp_pos _
lemma le (x : ℝ) : ρ x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

def cost (g : ℝ → ℝ) (y : ℝ) := g y ^ 2 * phi y

lemma cost_nonneg (g : ℝ → ℝ) (x : ℝ) : 0 ≤ cost g x :=
  mul_nonneg (sq_nonneg _) (phi_pos x).le

lemma first (g : ℝ → ℝ) :
    weighted (fun _ => 1) g 0 = ∫ y, cost g y := by
  simp only [weighted,sub_zero,mul_one,cost]

lemma second (g : ℝ → ℝ) :
    weighted ρ g 0 = ∫ y, ρ y * cost g y := by
  apply integral_congr_ae
  filter_upwards with y
  simp only [sub_zero,cost]
  ring

variable {g : ℝ → ℝ}
lemma int_cost (hg : Estimator g) : Integrable (cost g) := by
  apply (hg.int_risk 0).congr
  filter_upwards with y
  simp [riskAt,err,cost]

lemma upper (g : ℝ → ℝ) (y : ℝ) : ρ y * cost g y ≤ cost g y :=
  mul_le_of_le_one_left (cost_nonneg g y) (le _)

lemma int_weight (hg : Estimator g) : Integrable (fun y => ρ y * cost g y) := by
  apply (int_cost hg).mono_nonneg
  · have hm : Measurable ρ := by unfold ρ; fun_prop
    exact hm.aestronglyMeasurable.mul (int_cost hg).aestronglyMeasurable
  · exact Eventually.of_forall fun y => mul_nonneg (pos y).le (cost_nonneg g y)
  exact Eventually.of_forall (upper g)

theorem strict (hg : Estimator g) (h : weighted (fun _ => 1) g 0 = 1) :
    weighted ρ g 0 < 1 := by
  rw [first] at h
  rw [second]
  by_contra! hn
  have hi := int_cost hg
  have hw := int_weight hg
  have hz : (∫ y, cost g y - ρ y * cost g y) = 0 := by
    rw [integral_sub hi hw]
    linarith only [h,hn,integral_mono hw hi (upper g)]
  have hae : (fun y => cost g y - ρ y * cost g y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => sub_nonneg.mpr (upper g y))
      (hi.sub hw)).mp hz
  have hnz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have he : cost g =ᵐ[volume] 0 := by
    filter_upwards [hae,hnz] with y hy hy'
    have hp : ρ y < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_ne_zero hy'))
    change cost g y - ρ y * cost g y = 0 at hy
    rw [← one_sub_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left (sub_pos.mpr hp).ne'
  rw [integral_congr_ae he] at h
  simp at h

def mass (r : ℝ) := ∫ y in Ioo (-r) r, phi y
def spike (r : ℝ) := (Ioo (-r) r).indicator (fun _ => √((mass r)⁻¹))

theorem mass_pos {r : ℝ} (hr : 0 < r) : 0 < mass r := by
  have hh : 0 < volume (Ioo (-r) r) :=
    isOpen_Ioo.measure_pos _ ⟨0,neg_lt_zero.mpr hr,hr⟩
  rw [mass,← integral_indicator measurableSet_Ioo]
  refine (integral_pos_iff_support_of_nonneg
    (indicator_nonneg fun x _ => (phi_pos x).le) (Tail.int_phi.indicator measurableSet_Ioo)).mpr ?_
  apply hh.trans_le
  apply measure_mono
  intro x hx
  rw [Function.mem_support,indicator_of_mem hx]
  exact (phi_pos x).ne'

theorem admissible (r : ℝ) : Estimator (spike r) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo,
    ⟨√((mass r)⁻¹),Real.sqrt_nonneg _,fun y => ?_⟩⟩
  unfold spike
  by_cases hy : y ∈ Ioo (-r) r
  · rw [indicator_of_mem hy, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  rw [indicator_of_notMem hy,abs_zero]
  positivity

theorem normalized {r : ℝ} (hr : 0 < r) :
    weighted (fun _ => 1) (spike r) 0 = 1 := by
  have hp := mass_pos hr
  have he : cost (spike r) = fun y => (mass r)⁻¹ * (Ioo (-r) r).indicator phi y := by
    funext y
    by_cases hy : y ∈ Ioo (-r) r
    · simp only [cost,spike,indicator_of_mem hy,Real.sq_sqrt (inv_nonneg.mpr hp.le)]
    simp only [cost,spike,indicator_of_notMem hy,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
  rw [first,he,integral_const_mul,integral_indicator measurableSet_Ioo]
  exact inv_mul_cancel₀ hp.ne'

theorem interval {r : ℝ} (hr : 0 < r) :
    ρ r ≤ weighted ρ (spike r) 0 ∧ weighted ρ (spike r) 0 < 1 := by
  refine ⟨?_,strict (admissible r) (normalized hr)⟩
  have h := normalized hr
  rw [first] at h
  rw [second]
  have hle (y) : ρ r * cost (spike r) y ≤ ρ y * cost (spike r) y := by
    by_cases hy : y ∈ Ioo (-r) r
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (neg_le_neg (sq_le_sq' hy.1.le hy.2.le))) (cost_nonneg _ _)
    simp [cost,spike,hy]
  have hc := integral_mono ((int_cost (admissible r)).const_mul (ρ r)) (int_weight (admissible r)) hle
  rwa [integral_const_mul,h,mul_one] at hc

theorem limit :
    Tendsto (fun k : ℕ => weighted ρ (spike (1/(k+1:ℝ))) 0) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => ρ (1/(k+1:ℝ))) atTop (𝓝 1) := by
    have hc : Continuous ρ := by unfold ρ; fun_prop
    simpa [ρ,Function.comp_def] using (hc.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (Eventually.of_forall fun k => (interval (by positivity)).1)
    (Eventually.of_forall fun k => (interval (by positivity)).2.le)
end Obstruction

open Obstruction in
theorem nonclosure_example :
    (1,1) ∈ closure pairs ∧ (1,1) ∉ pairs := by
  constructor
  · apply mem_closure_of_tendsto ((tendsto_const_nhds (x:=(1:ℝ))).prodMk_nhds limit)
    refine Eventually.of_forall fun k => ⟨spike (1/(k+1:ℝ)),admissible _,?_⟩
    rw [normalized (by positivity)]
  · rintro ⟨g,hg,he⟩
    have h := strict hg (congrArg Prod.fst he).symm
    exact h.ne (congrArg Prod.snd he).symm
#print axioms nonclosure_example

end MainPaper.Gaussian
