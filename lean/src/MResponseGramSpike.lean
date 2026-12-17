import MResponseGramBase
noncomputable section
namespace MainPaper.Response
open MainPaper.Strict MainPaper.Carry MeasureTheory Matrix Set
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι]

theorem combo_ae {m : Measure ℝ} (v : ι → Lp ℝ 2 m) (f : ι → ℝ → ℝ) (z : ι → ℝ)
    (he : ∀ i, ⇑(v i) =ᵐ[m] f i) :
    ⇑(∑ i, z i • v i) =ᵐ[m] fun x ↦ ∑ i, z i * f i x := by
  have h (i : ι) : ∀ᵐ x ∂m, (z i • v i : Lp ℝ 2 m) x = z i * f i x := by
    filter_upwards [Lp.coeFn_smul (z i) (v i), he i] with x hx hx'
    rw [hx, Pi.smul_apply, hx', smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ z i • v i),
    ae_all_iff.mpr h] with x hx hx'
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ hx' i)

variable {a : ℝ} {Q T : ℝ → ℝ}
  (b : Regular Q T a) {A : Transform a Q T} (hA : Realizes A)
  (hn : ∀ v, ‖A v‖ ≤ ‖v‖) (ht : StrictMonoOn T U) (u : ι → ℝ)
  (hi : Function.Injective u) (hu : ∀ i, u i ∈ U)

def point (hu : ∀ i, u i ∈ U) (i : ι) := (b.spike_mem (hu i)).toLp (spike (u i))
def spikes (hu : ∀ i, u i ∈ U) (z : ι → ℝ) := ∑ i, z i • point b u hu i

theorem spikes_ae (z : ι → ℝ) :
    ⇑(spikes b u hu z) =ᵐ[rankMeasure a Q T] fun x ↦ ∑ i, z i * spike (u i) x :=
  combo_ae _ _ z (fun i ↦ (b.spike_mem (hu i)).coeFn_toLp)

include hA in
theorem transform_spikes (z : ι → ℝ) : A (spikes b u hu z) = ∑ i, z i • W b u i := by
  rw [spikes, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,point,b.on_spike hA (hu i)]
  rfl

omit [Fintype ι] in
include hi in
theorem point_pair [DecidableEq ι] (i j : ι) :
    inner ℝ (point b u hu i) (point b u hu j) = Λ b u i j := by
  rw [L2.inner_def]
  trans ∫ x, spike (u i) x * spike (u j) x ∂rankMeasure a Q T
  · apply integral_congr_ae
    filter_upwards [(b.spike_mem (hu i)).coeFn_toLp,(b.spike_mem (hu j)).coeFn_toLp] with x hx hy
    rw [Real.inner_apply,point,point,hx,hy]
  by_cases h : i = j
  · subst j
    have he : (fun x ↦ spike (u i) x * spike (u i) x) = spike (u i) := by
      funext x
      by_cases hx : x = u i <;> simp [spike, hx]
    rw [he, spike, integral_indicator (measurableSet_singleton _), integral_singleton,
      b.atom (hu i), smul_eq_mul, mul_one, Λ, diagonal_apply_eq]
    rfl
  rw [Λ, diagonal_apply_ne _ h]
  have he : (fun x ↦ spike (u i) x * spike (u j) x) = fun _ ↦ (0 : ℝ) := by
    funext x
    by_cases hx : x = u i
    · simp [spike,hx,hi.ne h]
    simp [spike,hx]
  rw [he, integral_zero]

variable [DecidableEq ι]
include hi
theorem lambda_quad (z : ι → ℝ) :
    z ⬝ᵥ (Λ b u *ᵥ z) = ‖spikes b u hu z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,spikes,sum_inner]
  simp only [dotProduct, mulVec, inner_sum, real_inner_smul_left,
    real_inner_smul_right, point_pair b u hi hu, mul_comm, Finset.mul_sum, mul_left_comm]

include hA hn ht hu in
theorem quadratic_gap :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z : ι → ℝ,
      z ⬝ᵥ (Γ b u *ᵥ z) ≤ ρ * (z ⬝ᵥ (Λ b u *ᵥ z)) := by
  obtain ⟨ρ,hρ,hlt,hgap⟩ := b.local_bound hA ht hn (finite_range u).isCompact (range_subset_iff.mpr hu)
  refine ⟨ρ,hρ,hlt,fun z ↦ ?_⟩
  rw [gamma_quad, ← transform_spikes b hA u hu, lambda_quad b u hi hu]
  apply hgap
  filter_upwards [spikes_ae b u hu z] with x hx hr
  rw [hx]
  exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (indicator_of_notMem
    (fun h ↦ hr ⟨i,(mem_singleton_iff.mp h).symm⟩) _)

#print axioms MainPaper.Response.quadratic_gap
end MainPaper.Response
