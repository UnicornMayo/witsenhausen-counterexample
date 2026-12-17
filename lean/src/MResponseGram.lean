import MResponseGramSigned
import MResponseGramSpectrum

/-! Simultaneous switch displacements. The same constant controls all
directions in the chosen finite family. -/
noncomputable section
namespace MainPaper.Response
open MainPaper.Strict MainPaper.Carry MeasureTheory Matrix Set
set_option maxHeartbeats 1700000
variable {ι : Type} [Fintype ι] {a : ℝ} {Q T : ℝ → ℝ}
  (b : Regular Q T a) {A : Transform a Q T} (hA : Realizes A)
  (hn : ∀ v, ‖A v‖ ≤ ‖v‖) (ht : StrictMonoOn T U) (u : ι → ℝ)
  (hi : Function.Injective u) (hu : ∀ i, u i ∈ U)
  (hj : ∀ i, Function.leftLim T (u i) < T (u i))

omit [Fintype ι] in
include b ht hu in
theorem between {i j : ι} (hij : u i < u j) : T (u i) < Function.leftLim T (u j) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hij
  have hvU : v ∈ U := ⟨(hu i).1.trans hv,hv'.trans (hu j).2⟩
  exact (ht (hu i) hvU hv).trans_le
    ((left_lub b.ordered (hu j)).1 ⟨v,⟨hvU.1,hv'⟩,rfl⟩)

include ht hi hu hj in
theorem gamma_pos : (Γ b u).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (gamma_herm b u)
  intro z hz
  rw [star_trivial, gamma_quad]
  apply pow_pos
  apply norm_pos_iff.mpr
  apply kernel_combo_ne (law_ne b.signal) (fun i ↦ Function.leftLim T (u i))
    (fun i ↦ T (u i)) _ _ hz
  · intro i j he
    rcases lt_trichotomy (u i) (u j) with h | h | h
    · exact False.elim (((hj i).trans (between b ht u hu h)).ne he)
    · exact hi h
    · exact False.elim (((hj j).trans (between b ht u hu h)).ne he.symm)
  · intro i j
    rcases le_or_gt (u i) (u j) with h|h
    · exact ((hj i).trans_le (b.ordered (hu i) (hu j) h)).ne
    exact (between b ht u hu h).ne'

variable [DecidableEq ι]

include hu hj in
theorem lambda_pair (z : ι → ℝ) :
    Λ b u *ᵥ (response b u *ᵥ z) = Γ b u *ᵥ z := by
  ext i
  rw [Λ, mulVec_diagonal, response_apply b u hu hj, gamma_apply]
  exact mul_div_cancel₀ _ (d_pos b u hu hj i).ne'

include hu hj in
theorem weight_pos {z : ι → ℝ} (hz : z ≠ 0) : 0 < weightedNorm b u z := by
  apply Real.sqrt_pos.mpr
  simpa only [star_trivial] using (lambda_pos b u hu hj).dotProduct_mulVec_pos hz

include hi in
theorem weighted_eq (z : ι → ℝ) :
    weightedNorm b u z = ‖spikes b u hu z‖ := by
  rw [weightedNorm, lambda_quad b u hi hu, Real.sqrt_sq (norm_nonneg _)]

include hi hu in
theorem weighted_sq (z : ι → ℝ) :
    weightedNorm b u z ^ 2 = z ⬝ᵥ (Λ b u *ᵥ z) := by
  rw [weighted_eq b u hi hu, lambda_quad b u hi hu]

include hi hu in
theorem weighted_add (z w : ι → ℝ) :
    weightedNorm b u (z+w) ≤ weightedNorm b u z + weightedNorm b u w := by
  simp only [weighted_eq b u hi hu, spikes, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  exact norm_add_le _ _

include hi hu in
theorem weighted_smul (c : ℝ) (z : ι → ℝ) :
    weightedNorm b u (c • z) = |c| * weightedNorm b u z := by
  simp only [weighted_eq b u hi hu, spikes, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, norm_smul, Real.norm_eq_abs]

include hi hu hj
theorem contraction {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg : ∀ z : ι → ℝ, z ⬝ᵥ (Γ b u *ᵥ z) ≤ ρ * (z ⬝ᵥ (Λ b u *ᵥ z))) (z : ι → ℝ) :
    weightedNorm b u (response b u *ᵥ z) ≤ ρ * weightedNorm b u z := by
  let y := response b u *ᵥ z
  have hv (x : ι → ℝ) : ‖∑ i, x i • W b u i‖ ≤ Real.sqrt ρ * weightedNorm b u x := by
    apply le_of_sq_le_sq _ (by unfold weightedNorm; positivity)
    rw [mul_pow, Real.sq_sqrt hρ, weighted_sq b u hi hu, ← gamma_quad]
    exact hg x
  change weightedNorm b u y ≤ _
  by_cases hy : y = 0
  · rw [hy]
    simp [weightedNorm, mul_nonneg hρ (Real.sqrt_nonneg _)]
  apply le_of_mul_le_mul_left _ (weight_pos b u hu hj hy)
  calc
    _ = y ⬝ᵥ (Γ b u *ᵥ z) := by
      rw [← sq, weighted_sq b u hi hu, show Λ b u *ᵥ y = _ from lambda_pair b u hu hj z]
    _ ≤ ‖∑ i, y i • W b u i‖ * ‖∑ i, z i • W b u i‖ := by
      rw [gamma_pair]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ (Real.sqrt ρ * weightedNorm b u y) * (Real.sqrt ρ * weightedNorm b u z) :=
      mul_le_mul (hv y) (hv z) (norm_nonneg _) ((norm_nonneg _).trans (hv y))
    _ = _ := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hρ]
      ring

include ht hA hn in
theorem matrix_result :
    (Γ b u).PosDef ∧ (Λ b u - Γ b u).PosDef ∧
    (∀ z ∈ spectrum ℂ ((response b u).map Complex.ofReal), z.im = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ z, z ⬝ᵥ (Γ b u *ᵥ z) ≤ ρ * (z ⬝ᵥ (Λ b u *ᵥ z))) ∧
      (∀ z, weightedNorm b u (response b u *ᵥ z) ≤ ρ * weightedNorm b u z) ∧
      (∀ z w, weightedNorm b u (response b u *ᵥ z - response b u *ᵥ w) ≤
        ρ * weightedNorm b u (z-w)) := by
  obtain ⟨ρ,hρ,hlt,hg⟩ := quadratic_gap b hA hn ht u hi hu
  have hp := gamma_pos b ht u hi hu hj
  have hl := lambda_pos b u hu hj
  have hd : (Λ b u - Γ b u).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (hl.1.sub hp.1)
    intro z hz
    rw [star_trivial, sub_mulVec, dotProduct_sub]
    have hz' := hl.dotProduct_mulVec_pos hz
    rw [star_trivial] at hz'
    exact sub_pos.mpr ((hg z).trans_lt (mul_lt_of_lt_one_left hz' hlt))
  have hc := contraction b u hi hu hj hρ hg
  refine ⟨hp,hd,response_spectrum (d_pos b u hu hj) hp hd,ρ,hρ,hlt,hg,hc,fun z w ↦ ?_⟩
  rw [← mulVec_sub]
  exact hc _

#check MainPaper.Response.matrix_result
#print axioms MainPaper.Response.matrix_result
end MainPaper.Response
