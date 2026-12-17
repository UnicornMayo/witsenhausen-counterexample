import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! Finite-dimensional separation in Lemma 4.2. Increasing a single
coordinate of a feasible budget leaves it feasible, so every separating
functional bounded below on the feasible set has nonnegative coefficients.
Strict separation forces a positive sum of coefficients. -/
noncomputable section
namespace MainPaper.Budget
set_option maxHeartbeats 1100000

theorem of_prices {ι : Type*} [Fintype ι] {A : Set (ι → ℝ)}
    (hclosed : IsClosed A) (hconv : Convex ℝ A) (hne : A.Nonempty)
    (hu : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A) {ξ : ι → ℝ}
    (hp : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ x ∈ A, ∑ i, w i * x i ≤ ∑ i, w i * ξ i) : ξ ∈ A := by
  classical
  by_contra h
  obtain ⟨f,b,hb,hf⟩ := geometric_hahn_banach_point_closed hconv hclosed h
  obtain ⟨z,hz⟩ := hne
  let E (i j : ι) : ℝ := if i = j then 1 else 0
  let u (i : ι) := f (E i)
  have repr (x : ι → ℝ) : (∑ i, u i * x i) = f x := by
    have he : (∑ i, x i • E i) = x := by
      funext j
      simp [Finset.sum_apply,E]
    calc
      _ = ∑ i, f (x i • E i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum,he]
  have hu0 (i : ι) : 0 ≤ u i := by
    by_contra! hi
    let t := (b - f z)/u i
    have ht : 0 ≤ t := div_nonneg_of_nonpos (sub_nonpos.mpr (hf z hz).le) hi.le
    have hz' : z + t • E i ∈ A := by
      apply hu z hz
      intro j
      change z j ≤ z j + t * E i j
      exact le_add_of_nonneg_right (mul_nonneg ht (by unfold E; split <;> simp))
    have he := hf _ hz'
    rw [map_add,map_smul,smul_eq_mul] at he
    have ht' : t * f (E i) = b - f z := div_mul_cancel₀ _ hi.ne
    linarith only [he, ht']
  let r := ∑ i, u i
  have hr : 0 < r := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hu0 i)) ?_
    intro h0
    have he := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (fun i _ => hu0 i)).mp h0.symm
    have hf0 (x : ι → ℝ) : f x = 0 := by
      rw [← repr]
      exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_left (he i hi) _
    exact (hb.trans (hf z hz)).ne ((hf0 ξ).trans (hf0 z).symm)
  have hs : ∑ i, r⁻¹ * u i = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨x,hx,hp'⟩ := hp (fun i => r⁻¹ * u i)
    (fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hu0 i)) hs
  simp only [mul_assoc,← Finset.mul_sum,repr] at hp'
  exact (mul_lt_mul_of_pos_left (hb.trans (hf x hx)) (inv_pos.mpr hr)).not_ge hp'

#print axioms of_prices
end MainPaper.Budget
