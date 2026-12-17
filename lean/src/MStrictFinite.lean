import MStrictOperator

/-! Uniform cost growth for finite changes of rank on a compact set. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry Set

namespace Regular
variable {Q T : ℝ → ℝ} {a : ℝ}

theorem finite_change (b : Regular Q T a) {A : Transform a Q T} (hA : Realizes A)
    {I : Set ℝ} (hI : IsCompact I) (hi : I ⊆ U) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : ∀ v : Space a Q T, (∀ᵐ u ∂rankMeasure a Q T, u ∉ I → v u = 0) →
      ‖A v‖^2 ≤ ρ * ‖v‖^2) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ∀ (f : ℝ → ℝ) (hf : Test U f), tsupport f ⊆ I →
      (∀ u ∈ U, |deriv f u| ≤ δ) → ∀ hp : ∀ u, 0 < 1+deriv f u,
      let D := hf.shift hp
      c * energy a Q T f ≤ increase Q T a D - saving T D := by
  let η := (1-ρ)/2
  have hη : 0 < η := half_pos (sub_pos.mpr hρ')
  have hη' : η < 1 := by unfold η; linarith
  have hden := sub_pos.mpr hη'
  have hc : 0 < 1-η-ρ/(1-η) := by
    rw [sub_pos,div_lt_iff₀ hden]
    have hid : (1-η)*(1-η) = ρ + η^2 := by unfold η; ring
    rw [hid]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hη)
  obtain ⟨δ,hd,hδη,hi'⟩ := b.increase_bounds hI hi hη
  refine ⟨δ,1-η-ρ/(1-η),hd,hδη.trans_lt hη',hc,?_⟩
  intro f hf ht hb hp D
  have he := (b.mem hf).coeFn_toLp
  have hg := hs ((b.mem hf).toLp f) (by
    filter_upwards [he] with u hu
    intro hu'
    exact hu.trans (image_eq_zero_of_notMem_tsupport fun h => hu' (ht h)))
  rw [b.on_test hA hf he,b.gain_eq (b.change_mem hf),b.energy_eq] at hg
  have hsave : saving T D ≤ ρ * energy a Q T f / (1-η) := by
    rw [le_div_iff₀ hden, mul_comm]
    exact (b.saving_bounds hf hp (b.change_mem hf)
      (fun u hu => (hb u hu).trans hδη)).1.trans hg
  have hinc : (1-η) * energy a Q T f ≤ increase Q T a D := (hi' hf hp ht hb).1
  rw [sub_mul (1-η), div_mul_eq_mul_div]
  exact sub_le_sub hinc hsave

#print axioms finite_change
end Regular
end MainPaper.Strict
