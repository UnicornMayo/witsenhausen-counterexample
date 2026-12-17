import ESeriesHeatError

/-! The error bound of the heat expansion on the full real interval. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {a b A₀ B₀ r D d L ℓ : ℝ} {n k : ℕ}

theorem Small.integrate (h : Small a b A₀ B₀ n k)
    (hD : 0 < D) (hd : 0 < d) (ha : a=(ℓ-L)/D) (hb : b=(d/D)^2-1) :
    |D^(k+1)*heat d L k - ∑ i ∈ Finset.range (n+1), P a b i * center D ℓ (i+k)| ≤
      √(π/2)*tail a b A₀ B₀ n k := by
  let r := d/D
  let A₁ (t : ℝ) := Space.K t * ψ k ((t+L)/d) /r^(k+1)
  let B₁ (i : ℕ) (t : ℝ) := P a b i * (Space.K t * ψ (i+k) ((t+ℓ)/D))
  have hi : Integrable A₁ volume := (center_int d L k).div_const _
  have hj (i : ℕ) (_ : i ∈ Finset.range (n+1)) : Integrable (B₁ i) volume :=
    (center_int D ℓ (i+k)).const_mul _
  have he : (∫ t, A₁ t) = D^(k+1)*heat d L k := by
    unfold A₁
    rw [integral_div]
    change center d L k / (d/D)^(k+1) = _
    rw [center_eq hd,div_pow]
    field_simp
  have hf (i : ℕ) : (∫ t, B₁ i t) = P a b i * center D ℓ (i+k) := by
    unfold B₁ center
    rw [integral_const_mul]
  have hs := integrable_finsetSum _ hj
  simp_rw [←he,←hf]
  rw [←integral_finsetSum _ hj,←integral_sub hi hs]
  let C := phi 0 * tail a b A₀ B₀ n k
  have ht : √(π/2)*tail a b A₀ B₀ n k = ∫ t, Space.K t*C := by
    rw [integral_mul_const,Space.K_first,←constant,mul_assoc]
  rw [ht,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.sub hs).norm (Space.K1_int.mul_const _)
  intro t
  have hh := h.error (div_pos hd hD) hb ((t+ℓ)/D)
  rw [show ((t+ℓ)/D-a)/(d/D)=(t+L)/d by rw [ha];field_simp;ring] at hh
  have hw := mul_le_mul_of_nonneg_left hh (Space.K_pos t).le
  rw [←abs_of_pos (Space.K_pos t),←abs_mul, mul_sub, Finset.mul_sum] at hw
  rw [abs_of_pos (Space.K_pos t)] at hw
  change ‖A₁ t - ∑ i ∈ Finset.range (n+1), B₁ i t‖ ≤ Space.K t * C
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq (congrArg abs ?_)) hw
  unfold A₁ B₁ r
  rw [mul_div_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms Small.integrate
end AppendixE.Series.Thermal
