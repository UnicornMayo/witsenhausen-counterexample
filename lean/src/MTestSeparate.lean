import MTestInf
import Mathlib.Analysis.LocallyConvex.Separation

/-! The lower bounds on all real linear functionals characterize the
closed risk set. No sign or normalization is imposed on the coefficients. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory Set AppendixA
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] (T : ι → Test)

theorem separating_coefficients {v : ι → ℝ} (hc : Convex ℝ (closure (attainable T)))
    (hv : v ∉ closure (attainable T)) :
    ∃ α : ι → ℝ, (↑(∑ i, α i * v i) : EReal) < lower T α := by
  classical
  obtain ⟨f,r,hv',hf⟩ := geometric_hahn_banach_point_closed hc isClosed_closure hv
  let e := fun i j : ι => if j = i then (1:ℝ) else 0
  let α := fun i => f (e i)
  have hrepr (x : ι → ℝ) : ∑ i, α i * x i = f x := by
    have hx : (∑ i, x i • e i) = x := by
      funext j
      simp [Finset.sum_apply,e]
    calc
      _ = ∑ i, f (x i • e i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = f x := by rw [← map_sum,hx]
  refine ⟨α,(EReal.coe_lt_coe_iff.mpr ((hrepr v).trans_lt hv')).trans_le ?_⟩
  apply (lower_iff T α r).mpr
  intro g hg
  unfold objective
  rw [hrepr (fun i => (T i).value g)]
  exact (hf _ (subset_closure (s:=attainable T) ⟨g,hg,rfl⟩)).le

theorem closed_lower {v : ι → ℝ} (hv : v ∈ closure (attainable T)) (α : ι → ℝ) :
    lower T α ≤ (↑(∑ i, α i * v i) : EReal) := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h
  have HC : IsClosed {x : ι → ℝ | r ≤ ∑ i, α i * x i} :=
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))
  have hs : attainable T ⊆ {x : ι → ℝ | r ≤ ∑ i, α i * x i} := by
    rintro _ ⟨g,hg,rfl⟩
    exact (lower_iff T α r).mp hr'.le g hg
  exact (EReal.coe_lt_coe_iff.mp hr).not_ge (closure_minimal hs HC hv)

/-- Equation (major) and the exact error from using a trial value q. -/
theorem major {a b c χ : ℝ} (hc : 0 < c) (hχ : 0 < χ) (ha : c*χ ≤ a) (q : ℝ) :
    b^2/a ≤ 2*q*b-a*q^2+(b-a*q)^2/(c*χ) ∧
    2*q*b-a*q^2+(b-a*q)^2/(c*χ)-b^2/a = a*(a/(c*χ)-1)*(q-b/a)^2 := by
  have hp := mul_pos hc hχ
  have hp' := hp.trans_le ha
  have he : 2*q*b-a*q^2+(b-a*q)^2/(c*χ)-b^2/a = a*(a/(c*χ)-1)*(q-b/a)^2 := by
    field_simp
    ring
  refine ⟨sub_nonneg.mp ?_,he⟩
  rw [he]
  exact mul_nonneg (mul_nonneg hp'.le (sub_nonneg.mpr ((one_le_div hp).mpr ha))) (sq_nonneg _)

def majorant (α : ι → ℝ) (c : ℝ) (χ q : ℝ → ℝ) (y : ℝ) :=
  (2*q y*C₁ T α y - C₂ T α y*q y^2 + (C₁ T α y-C₂ T α y*q y)^2/(c*χ y))*phi y

theorem majorant_bound (α : ι → ℝ) {c : ℝ} {χ : ℝ → ℝ} (hc : 0 < c)
    (hχ : ∀ᵐ y ∂volume, 0 < χ y) (ha : ∀ᵐ y ∂volume, c*χ y ≤ C₂ T α y)
    (q : ℝ → ℝ) (hi : Integrable (majorant T α c χ q)) :
    (↑(base T α - ∫ y, majorant T α c χ q y) : EReal) ≤ lower T α := by
  apply (lower_iff T α _).mpr
  intro g hg
  have hh : (fun y => 2*B T α y*g y-A T α y*(g y)^2) ≤ᵐ[volume] majorant T α c χ q := by
    filter_upwards [hχ,ha] with y h1 h2
    have hp := (mul_pos hc h1).trans_le h2
    have h3 : 2*C₁ T α y*g y-C₂ T α y*g y^2 ≤ C₁ T α y^2/C₂ T α y := by
      rw [le_div_iff₀ hp]
      linarith only [sq_nonneg (C₁ T α y-C₂ T α y*g y)]
    have h4 := mul_le_mul_of_nonneg_right
      (h3.trans (major hc h1 h2 (q y)).1) (phi_pos y).le
    unfold majorant
    refine le_trans (le_of_eq ?_) h4
    have hp' := phi_pos y
    unfold C₁ C₂
    field_simp
  have hu := integral_mono_ae (difference_int T α hg) hi hh
  rw [difference T α hg] at hu
  linarith only [hu]
end MainPaper.Gaussian
