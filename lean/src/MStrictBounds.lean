import MStrictEnergy
import MStrictKernelBound

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry AppendixF MainPaper.Ordered
set_option maxHeartbeats 1500000
variable {a η δ : ℝ} {Q T f : ℝ → ℝ}

def gain (T f : ℝ → ℝ) := ∫ y, (Mix.p (R.map T) y)⁻¹ * (change T f y)^2

theorem change_scale (T : ℝ → ℝ) (hf : Test U f) (t : ℝ) :
    change T (t • f) = t • change T f := by
  funext y
  simp only [change,hf.scale_deriv,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem gain_scale (T : ℝ → ℝ) (hf : Test U f) (t : ℝ) :
    gain T (t • f) = t^2 * gain T f := by
  unfold gain
  rw [change_scale T hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem Test.pos (hf : Test U f) (hd : δ < 1) (hb : ∀ u ∈ U, |deriv f u| ≤ δ) :
    ∀ u, 0 < 1 + deriv f u :=
  deriv_pos hf.2 (fun u hu => by linarith [(abs_le.mp (hb u hu)).1])

def Test.shift (hf : Test U f) (hp : ∀ u, 0 < 1+deriv f u) : Shift :=
  Shift.smooth hf.1 hf.2 hp

namespace Regular
variable (b : Regular Q T a)
include b

theorem gain_eq (hf : MemLp (change T f) 2 (obs (R.map T))) :
    ‖hf.toLp (change T f)‖^2 = gain T f := by
  rw [Budget.lp_sq,gain]
  trans ∫ y, change T f y ^ 2 ∂obs (R.map T)
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy]
  have hm : Measurable (fun y => (Mix.p (R.map T) y)⁻¹) := (p_meas _).inv
  rw [obs, integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (Mix.p_pos (law_ne b.signal) _).le), smul_eq_mul]

theorem saving_bounds (hf : Test U f) (hp : ∀ u, 0 < 1 + deriv f u)
    (hm : MemLp (change T f) 2 (obs (R.map T))) (hb : ∀ u ∈ U, |deriv f u| ≤ η) :
    (1-η)*saving T (hf.shift hp) ≤ gain T f ∧
    gain T f ≤ (1+η)*saving T (hf.shift hp) := by
  let D := hf.shift hp
  have he : Uchange D T = change T f := change_eq T hf.1 hf.2 hp
  have hi := saving_int D b.signal b.second
  have hj := (obs_integrable_iff (law_ne b.signal) _).mp hm.integrable_sq
  have hr (y : ℝ) :
      let p := Mix.p (R.map T) y
      let q := Mix.p (R.map (T ∘ D.v.symm)) y
      (1-η) * (Uchange D T y ^ 2 / q) ≤ p⁻¹ * change T f y ^ 2 ∧
      p⁻¹ * change T f y ^ 2 ≤ (1+η) * (Uchange D T y ^ 2 / q) := by
    intro p q
    obtain ⟨hl,hu⟩ := D.density_bounds b.signal y (1-η) (1+η) (fun u hu => by
      change 1 - η ≤ 1 + deriv f u ∧ 1 + deriv f u ≤ 1 + η
      obtain ⟨l,h⟩ := abs_le.mp (hb u hu)
      constructor <;> linarith)
    have h₁ : 0 < p := Mix.p_pos (law_ne b.signal) _
    have h₂ : 0 < q := Mix.p_pos (moved_ne D b.signal) _
    rw [he,← div_eq_inv_mul, ← mul_div_assoc, ← mul_div_assoc]
    constructor
    · apply (div_le_div_iff₀ h₂ h₁).mpr
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (change T f y)), show p = _ from rfl,
        show q = _ from rfl]
    · apply (div_le_div_iff₀ h₁ h₂).mpr
      linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (change T f y)), show p = _ from rfl,
        show q = _ from rfl]
  unfold gain saving
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul _) hj (fun y => (hr y).1),
    integral_mono hj (hi.const_mul _) (fun y => (hr y).2)⟩

theorem increase_bounds {I : Set ℝ} (hI : IsCompact I) (hi : I ⊆ U) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∀ {f : ℝ → ℝ} (hf : Test U f)
      (hp : ∀ u, 0 < 1+deriv f u), tsupport f ⊆ I → (∀ u ∈ U, |deriv f u| ≤ δ) →
      (1-η) * energy a Q T f ≤ increase Q T a (hf.shift hp) ∧
      increase Q T a (hf.shift hp) ≤ (1+η) * energy a Q T f := by
  obtain ⟨δ,hd,hA⟩ := area_uniform b.continuous b.smooth hI hi hη
  have hδ := lt_min hd hη
  refine ⟨min δ η,hδ,min_le_right _ _,?_⟩
  intro f hf hp hs hb
  have ha (u : ℝ) :
      (1-η) * (a * deriv Q u * (f u)^2) ≤ 2*a * area Q ((hf.shift hp).v u) u ∧
      2*a * area Q ((hf.shift hp).v u) u ≤ (1+η) * (a * deriv Q u * (f u)^2) := by
    change _ ≤ 2*a * area Q (u+f u) u ∧ 2*a * area Q (u+f u) u ≤ _
    by_cases hu : u ∈ I
    · obtain ⟨hl,hh⟩ := hA u hu (f u)
        ((hf.small hδ.le hb u (hi hu)).trans (min_le_left _ _))
      constructor
      · linarith only [mul_le_mul_of_nonneg_left hl b.pos.le]
      · linarith only [mul_le_mul_of_nonneg_left hh b.pos.le]
    simp [image_eq_zero_of_notMem_tsupport (fun h => hu (hs h)),area]
  have he := b.int_energy (b.mem hf)
  have hj := (b.transport (hf.shift hp)).1
  unfold energy increase
  rw [dT_restrict, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (he.const_mul _) (hj.const_mul _) (fun u => (ha u).1),
    integral_mono (hj.const_mul _) (he.const_mul _) (fun u => (ha u).2)⟩

end Regular
#print axioms Regular.saving_bounds
#print axioms Regular.increase_bounds
end MainPaper.Strict
