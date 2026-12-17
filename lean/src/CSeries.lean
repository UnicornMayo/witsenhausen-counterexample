import CStrip

/-! The geometric series and Poisson argument from LatticeSum with
an arbitrary relative strip constant. -/
noncomputable section
namespace GridTransfer
open Filter Real MeasureTheory Topology
open scoped FourierTransform

private lemma geom {B : ℝ} (hb : 0 < B) (k M : ℝ) :
    HasSum (fun n : ℤ => exp (-B * |(n:ℝ)|) * k * M - if n = 0 then (k-1)*M else 0)
      ((1+2*k/(exp B-1))*M) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-B)).le
    (exp_lt_one_iff.mpr (by linarith))
  have hs : HasSum (fun n : ℤ => exp (-B * |(n:ℝ)|))
      ((1-exp (-B))⁻¹ + (1-exp (-B))⁻¹ * exp (-B)) := by
    apply HasSum.of_nat_of_neg_add_one
    · convert! hg using 1
      ext n
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), mul_comm, exp_nat_mul]
    · convert! hg.mul_right (exp (-B)) using 1
      ext n
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity), mul_add, mul_one, exp_add,
        mul_comm (-B) (n:ℝ), exp_nat_mul]
  have hc : 0 < exp B - 1 := by linarith [one_lt_exp_iff.mpr hb]
  have he : ((1-exp (-B))⁻¹ + (1-exp (-B))⁻¹ * exp (-B))*k*M - (k-1)*M =
      (1+2*k/(exp B-1))*M := by
    rw [exp_neg, show 1-(exp B)⁻¹ = (exp B-1)/exp B by field_simp, inv_div]
    field_simp
    ring
  rw [← he]
  exact ((hs.mul_right k).mul_right M).sub (hasSum_ite_eq (0:ℤ) ((k-1)*M))

theorem Strip.lattice (p : Strip) (J : Finset ℤ) :
    ∑ n ∈ J, p.f n ≤ (1+2*p.B/(exp (2*π*p.R)-1)) * (∫ x, p.f x) := by
  let g := fun n : ℤ => 𝓕 (fun x : ℝ => p.F x) n
  let M := ∫ x, p.f x
  let B := 2*π*p.R
  let q := fun n : ℤ => exp (-B * |(n:ℝ)|) * p.B * M - if n = 0 then (p.B-1)*M else 0
  have hp := p.Rpos
  have hg : HasSum q ((1+2*p.B/(exp B-1))*M) := geom (by unfold B; positivity) p.B M
  have hle : ∀ n, ‖g n‖ ≤ q n := by
    intro n
    by_cases hn : n = 0
    · simp [g, q, hn, p.zero, M]
      linarith
    · simpa only [q, ite_eq_right hn, sub_zero] using p.coefficient n
  have hs : Summable g := Summable.of_norm_bounded hg.summable hle
  have hPoisson : (∑' n : ℤ, p.F (n:ℝ)) = ∑' n : ℤ, g n := by
    simpa only [zero_add, fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one] using
      Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable p.continuous one_lt_two p.decayO hs 0
  have hi : Summable (fun n : ℤ => p.f n) := by
    have ht : Summable (fun n : ℤ => p.F (n:ℝ)) := summable_of_isBigO
      (Real.summable_abs_int_rpow one_lt_two) (p.decayO.comp_tendsto Int.tendsto_coe_cofinite)
    simpa only [p.real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.pos _)] using ht.norm
  have hj : ∑' n : ℤ, p.f n = (∑' n : ℤ, g n).re := by
    rw [← hPoisson]
    simp_rw [p.real, ← Complex.ofReal_tsum, Complex.ofReal_re]
  calc
    ∑ n ∈ J, p.f n ≤ ∑' n : ℤ, p.f n := hi.sum_le_tsum J (fun _ _ => p.pos _)
    _ ≤ ‖∑' n : ℤ, g n‖ := hj.le.trans (Complex.re_le_norm _)
    _ ≤ ∑' n : ℤ, ‖g n‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℤ, q n := hs.norm.tsum_le_tsum hle hg.summable
    _ = _ := hg.tsum_eq


end GridTransfer
