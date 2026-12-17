import AStatHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-! Integral of the comparison kernel by a single arctangent primitive. -/

noncomputable section
namespace AppendixA.Stationary
open Real Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 1800000

lemma even_int {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (hp : IntegrableOn f (Ioi 0)) :
    Integrable f ∧ (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  have him : (fun x : ℝ => -x) '' Ioi 0 = Iio 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_Iio.mpr (neg_lt_zero.mpr (mem_Ioi.mp hy))
    · intro hx
      exact ⟨-x, mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp hx)),neg_neg x⟩
  have hd : ∀ x ∈ Ioi (0:ℝ),
      HasDerivWithinAt (fun y => -y) (-1) (Ioi 0) x :=
    fun x _ => (hasDerivAt_id' x).neg.hasDerivWithinAt
  have hn : IntegrableOn f (Iio 0) := by
    rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
      (fun _ _ _ _ h => neg_injective h)]
    simpa only [abs_neg, abs_one, one_smul, hf] using hp
  have hm : IntegrableOn f (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact hn
  have hi : Integrable f := by
    simpa only [Iic_union_Ioi,integrableOn_univ] using hm.union hp
  refine ⟨hi,?_⟩
  have hq := integral_comp_neg_Ioi 0 f
  simp only [hf,neg_zero] at hq
  rw [← integral_add_compl measurableSet_Ioi hi,compl_Ioi,← hq,two_mul]

def prim (c z : ℝ) :=
  (2 / √(c*(c+4))) * arctan (((c+2)*exp z-2) / √(c*(c+4)))

lemma deriv_prim {c : ℝ} (hc : 1 ≤ c) (z : ℝ) :
    HasDerivAt (prim c) (1/E c z) z := by
  have hp : 0 < c := by linarith
  have hr : 0 < √(c*(c+4)) := by positivity
  have ht := E_pos hc z
  have hz := exp_pos z
  have hh : 0 < 1 + (((c+2)*exp z-2)/√(c*(c+4)))^2 := by positivity
  unfold prim
  convert (((((Real.hasDerivAt_exp z).const_mul (c+2)).sub_const 2).div_const
    (√(c*(c+4)))).arctan.const_mul (2 / √(c*(c+4)))) using 1 <;> try rfl
  field_simp
  rw [sq_sqrt (by positivity), E, cosh_eq, exp_neg]
  field_simp
  ring

lemma prim_top {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (prim c) atTop (𝓝 ((2/√(c*(c+4))) * (π/2))) := by
  have hp : 0 < c := by linarith
  have ht : Tendsto (fun z => (c+2)*exp z-2) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_exp_atTop.const_mul_atTop (by linarith))
  exact tendsto_const_nhds.mul (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    (ht.atTop_div_const (by positivity : 0 < √(c*(c+4)))))

lemma prim_bot {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (prim c) atBot (𝓝 ((2/√(c*(c+4))) * (-arcsin (2/(c+2))))) := by
  have hp : 0 < c := by linarith
  have hs : 0 < c+2 := by positivity
  have hm : (2:ℝ)/(c+2) ∈ Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hs]; linarith
    · rw [div_lt_iff₀ hs]; linarith
  have hr : √(1-(2/(c+2))^2) = √(c*(c+4))/(c+2) := by
    rw [show 1-(2/(c+2))^2 = c*(c+4)/(c+2)^2 by field_simp; ring,
      sqrt_div (by positivity), sqrt_sq hs.le]
  have he : (-arcsin (2/(c+2))) = arctan (((c+2)*0-2)/√(c*(c+4))) := by
    rw [arcsin_eq_arctan hm,hr,← arctan_neg]
    congr 1
    field_simp
    ring
  rw [he]
  exact tendsto_const_nhds.mul (continuous_arctan.continuousAt.tendsto.comp
    (((tendsto_const_nhds.mul tendsto_exp_atBot).sub_const 2).div_const _))

theorem primitive_integral {c : ℝ} (hc : 1 ≤ c) :
    Integrable (fun z => 1/E c z) ∧
    (∫ z, 1/E c z) = (π+2*arcsin (2/(c+2))) / √(c*(c+4)) := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a:=0)
    (fun x _ => deriv_prim hc x) (fun x _ => (one_div_pos.mpr (E_pos hc x)).le)
    (prim_top hc)
  have h := (even_int (f:=fun z => 1/E c z) (fun z => by simp [E]) hi).1
  refine ⟨h, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto (deriv_prim hc) h (prim_bot hc) (prim_top hc)]
  ring

#print axioms primitive_integral
end AppendixA.Stationary
