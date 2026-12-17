import LatticeShift
import LatticeKernel

noncomputable section
namespace AppendixC
open Filter Real MeasureTheory Topology
open scoped FourierTransform

private lemma geom {B : ℝ} (hb : 0 < B) (M : ℝ) :
    HasSum (fun n : ℤ => exp (-B * |(n:ℝ)|) * (7/2) * M - if n = 0 then (5/2)*M else 0)
      ((1+7/(exp B-1))*M) := by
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
  have he : ((1-exp (-B))⁻¹ + (1-exp (-B))⁻¹ * exp (-B))*(7/2)*M - (5/2)*M =
      (1+7/(exp B-1))*M := by
    rw [exp_neg, show 1-(exp B)⁻¹ = (exp B-1)/exp B by field_simp, inv_div]
    field_simp
    ring
  rw [← he]
  exact ((hs.mul_right (7/2)).mul_right M).sub (hasSum_ite_eq (0:ℤ) ((5/2)*M))

theorem Strip.lattice (p : Strip) (J : Finset ℤ) :
    ∑ n ∈ J, p.f n ≤ (1+7/(exp (2*π*p.R)-1)) * (∫ x, p.f x) := by
  let g := fun n : ℤ => 𝓕 (fun x : ℝ => p.F x) n
  let M := ∫ x, p.f x
  let B := 2*π*p.R
  let q := fun n : ℤ => exp (-B * |(n:ℝ)|) * (7/2) * M - if n = 0 then (5/2)*M else 0
  have hp := p.Rpos
  have hg : HasSum q ((1+7/(exp B-1))*M) := geom (by unfold B; positivity) M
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


namespace Kernel

variable {ι : Type*} [Fintype ι] [Nonempty ι] (k : Kernel ι) {h : ℝ}

private lemma stay (hp : 0 < h) (z : ℂ) (hz : |z.im| ≤ 1/(6*h)) :
    |((h:ℂ)*z).im| ≤ 1/6 := by
  rw [le_div_iff₀ (by positivity)] at hz
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    abs_mul, abs_of_pos hp]
  linarith

def rescale (hp : 0 < h) : Strip where
  R := 1/(6*h)
  Rpos := by positivity
  F := fun z => k.valueC (h*z)
  f := fun x => k.value (h*x)
  real := by intro x; rw [← Complex.ofReal_mul, k.valueC_real]
  pos := fun x => (k.value_pos _).le
  diff := by
    intro z hz
    exact (k.analytic _ (stay hp z hz)).comp z (show DifferentiableAt ℂ
      (fun u : ℂ => h*u) z by fun_prop)
  major := by
    intro z hz
    simpa using k.strip _ (stay hp z hz)
  decay := by
    obtain ⟨A, hA, hb⟩ := k.decay
    refine ⟨A * (1+1/h^2), by positivity, fun x => (hb _).trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ hA.le
    field_simp
    nlinarith [sq_nonneg (h^2*x)]

theorem lattice (hp : 0 < h) (J : Finset ℤ) :
    h / (1+7/(exp (π/(3*h))-1)) * ∑ n ∈ J, k.value ((n:ℝ)*h) ≤ ∫ x, k.value x := by
  have hl := (k.rescale hp).lattice J
  change ∑ n ∈ J, k.value (h*(n:ℝ)) ≤
    (1+7/(exp (2*π*(1/(6*h)))-1)) * (∫ x : ℝ, k.value (h*x)) at hl
  rw [show 2*π*(1/(6*h)) = π/(3*h) by ring, Measure.integral_comp_mul_left,
    abs_of_pos (by positivity), smul_eq_mul] at hl
  have hb : 1 < exp (π/(3*h)) := one_lt_exp_iff.mpr (by positivity)
  have hc : 0 < 1+7/(exp (π/(3*h))-1) := by have := sub_pos.mpr hb; positivity
  simp_rw [show ∀ n : ℤ, (n:ℝ)*h = h*(n:ℝ) from fun n => mul_comm _ _]
  apply (mul_le_mul_of_nonneg_left hl (div_pos hp hc).le).trans
  set C := 1+7/(exp (π/(3*h))-1)
  exact le_of_eq (by field_simp)

theorem lattice_mesh (J : Finset ℤ) :
    20000 / (20001*12) * ∑ n ∈ J, k.value ((n:ℝ)/12) ≤ ∫ x, k.value x := by
  have h := k.lattice (h:=1/12) (by norm_num) J
  simp_rw [show ∀ n : ℤ, (n:ℝ)*(1/12) = (n:ℝ)/12 from fun n => mul_one_div _ _] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg
    (fun _ _ => (k.value_pos _).le))) h
  have he := epsilon_bound (h:=1/12) (by norm_num) le_rfl
  have hb : 1 < exp (π/(3*(1/12))) := one_lt_exp_iff.mpr (by positivity)
  have hp := sub_pos.mpr hb
  rw [le_div_iff₀ (by positivity)]
  linarith

end Kernel
end AppendixC

#print axioms AppendixC.Kernel.strip_exact
#print axioms AppendixC.Kernel.lattice
#print axioms AppendixC.epsilon_bound
