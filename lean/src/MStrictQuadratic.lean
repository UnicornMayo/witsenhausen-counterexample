import MStrictBounds
import MStrictPair
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry AppendixF Filter Topology
set_option maxHeartbeats 1500000

private theorem diff_bound {I S E G η : ℝ} (hη : 0 < η) (hu : η < 1)
    (he : 0 ≤ E) (hopt : S ≤ I) (hi : (1-η)*E ≤ I ∧ I ≤ (1+η)*E)
    (hs : (1-η)*S ≤ G ∧ G ≤ (1+η)*S) :
    |I - S - (E - G)| ≤ 3*η*E := by
  have hh : η * S ≤ η * (2 * E) := mul_le_mul_of_nonneg_left
    (hopt.trans (hi.2.trans (mul_le_mul_of_nonneg_right (by linarith) he))) hη.le
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,hs.1,hs.2,hh]

variable {a : ℝ} {Q T f : ℝ → ℝ}

theorem Test.scaled_bound (hf : Test U f) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∀ u ∈ U, |deriv (t • f) u| ≤ δ := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  refine ⟨δ/C,div_pos hd hC,fun t ht u _ => ?_⟩
  rw [hf.scale_deriv,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb u) (abs_nonneg t)).trans ((le_div_iff₀ hC).mp ht)

namespace Regular
variable (b : Regular Q T a)
include b

theorem quadratic (hf : Test U f)

    {η : ℝ} (hη : 0 < η) (hu : η < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
    ∃ hp : ∀ u, 0 < 1 + deriv (t • f) u,
      let D := (hf.scale t).shift hp
      |J a Q (T ∘ D.v.symm) - J a Q T - t^2*(energy a Q T f - gain T f)| ≤
        3*η * t^2 * energy a Q T f := by
  obtain ⟨δ,hd,hδ,hi⟩ := b.increase_bounds hf.compact hf.2 hη
  obtain ⟨r,hr,ht⟩ := hf.scaled_bound hd
  refine ⟨r,hr,fun t h => ?_⟩
  have h₁ := hf.scale t
  have h₂ := ht t h
  have hp := h₁.pos (hδ.trans_lt hu) h₂
  refine ⟨hp,?_⟩
  intro D
  have hs := b.saving_bounds h₁ hp (b.change_mem h₁) (fun u hu => (h₂ u hu).trans hδ)
  have ht' : tsupport (t • f) ⊆ tsupport f :=
    tsupport_mul_subset_right (f := fun _ => t) (g := f)
  have he : 0 ≤ energy a Q T (t • f) := (b.energy_eq (b.mem h₁)) ▸ sq_nonneg _
  have hz := diff_bound hη hu he (b.optimal D) (hi h₁ hp ht' h₂) hs
  rw [energy_scale,gain_scale T hf,← mul_sub,← mul_assoc (3*η)] at hz
  rw [b.carry D]
  exact hz

theorem contract (hf : Test U f) :
    gain T f ≤ energy a Q T f := by
  have he : Tendsto (fun η : ℝ => energy a Q T f + 3*η*energy a Q T f)
      (𝓝[>] 0) (𝓝 (energy a Q T f)) := by
    have hc : Continuous (fun η : ℝ => energy a Q T f + 3*η*energy a Q T f) := by fun_prop
    simpa only [mul_zero,zero_mul,add_zero] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto he
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with η hη
  obtain ⟨r,hr,ht⟩ := b.quadratic hf hη.1 hη.2
  obtain ⟨hp,h⟩ := ht r (abs_of_pos hr).le
  let D := (hf.scale r).shift hp
  change |J a Q (T ∘ D.v.symm) - J a Q T - _| ≤ _ at h
  rw [b.carry D] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [(abs_le.mp h).2,b.optimal D]

end Regular
#print axioms Regular.contract
#print axioms Regular.quadratic
end MainPaper.Strict
