import MBridgeBinaryBConvexBase
import BBase
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Midpoint coordinates for the Gaussian binary comparison.
The normalization is proved for all positive separations, independently of
the hypotheses needed to interpolate the integrals. -/
noncomputable section
namespace AppendixB.Binary
open Real MeasureTheory AppendixA
set_option maxHeartbeats 2000000

def ell (c α y : ℝ) := phi y / (1+c*exp (-α*y^2))
def leftDensity (p : Params) (d L y : ℝ) := exp L * ell p.c₁ p.α₁ (y+d/2)
def rightDensity (p : Params) (d y : ℝ) := ell p.c₂ p.α₂ (y-d/2)
def overlap (p : Params) (d L y : ℝ) :=
  leftDensity p d L y * rightDensity p d y / (leftDensity p d L y + rightDensity p d y)
def B (p : Params) (d L : ℝ) := d^2 * ∫ y, overlap p d L y
def F (p : Params) (ξ L : ℝ) := log (B p (√ξ) L / √ξ) + ξ/8

def kernel (p : Params) (ξ L z : ℝ) := 1/(√(2*π)*den p ξ L z)
variable {p : Params} {d ξ L : ℝ}

lemma kernel_pos (p : Params) (ξ L z : ℝ) : 0 < kernel p ξ L z :=
  div_pos one_pos (mul_pos (by positivity) (den_pos _ _ _ _))

lemma continuous_kernel (p : Params) (ξ L : ℝ) : Continuous (kernel p ξ L) := by
  unfold kernel
  apply Continuous.div continuous_const
  · unfold den raw
    fun_prop
  · exact fun z => (mul_pos (by positivity : 0 < √(2*π)) (den_pos p ξ L z)).ne'

lemma den_lower (p : Params) (ξ L z : ℝ) : exp (z^2/(2*ξ)-|L|) ≤ den p ξ L z := by
  let u := z^2/(2*ξ)
  have hc := p.hc₁
  have hc' := p.hc₂
  have h1 := le_mul_of_one_le_right (exp_pos (u+z/2-L)).le
    (show 1 ≤ 1+p.c₁*exp (-p.α₁*(2*u+z+ξ/4)) by exact le_add_of_nonneg_right (by positivity))
  have h2 := le_mul_of_one_le_right (exp_pos (u-z/2)).le
    (show 1 ≤ 1+p.c₂*exp (-p.α₂*(2*u-z+ξ/4)) by exact le_add_of_nonneg_right (by positivity))
  change exp (u-|L|) ≤ raw p ξ L z u
  unfold raw
  refine le_trans ?_ (add_le_add h1 h2)
  rcases le_total 0 z with hz|hz
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith [le_abs_self L])) (exp_pos _).le
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith [abs_nonneg L]))

lemma kernel_int (p : Params) (hξ : 0 < ξ) (L : ℝ) :
    Integrable (kernel p ξ L) volume := by
  have i := (integrable_exp_neg_mul_sq (show 0 < 1/(2*ξ) by positivity)).const_mul (exp |L|/√(2*π))
  refine i.mono' (continuous_kernel _ _ _).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_eq_abs,abs_of_pos (kernel_pos _ _ _ _),kernel]
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity :
    0 < √(2*π)*exp (z^2/(2*ξ)-|L|))
    (mul_le_mul_of_nonneg_left (den_lower p ξ L z) (by positivity))).trans ?_
  rw [exp_sub,show -(1/(2*ξ))*z^2 = -(z^2/(2*ξ)) by ring,exp_neg]
  exact le_of_eq (by field_simp)

lemma overlap_eq (p : Params) (d L y : ℝ) :
    overlap p d L y = ((leftDensity p d L y)⁻¹ + (rightDensity p d y)⁻¹)⁻¹ := by
  have hp := p.hc₁
  have hq := p.hc₂
  have hm : 0 < leftDensity p d L y := by unfold leftDensity ell phi; positivity
  have hn : 0 < rightDensity p d y := by unfold rightDensity ell phi; positivity
  rw [overlap,show (leftDensity p d L y)⁻¹ + (rightDensity p d y)⁻¹ =
    (leftDensity p d L y + rightDensity p d y)/(leftDensity p d L y * rightDensity p d y)
    by field_simp; ring, inv_div]

lemma reparam (p : Params) (hd : 0 < d) (L y : ℝ) :
    kernel p (d^2) L (d*y) = exp (d^2/8)*overlap p d L y := by
  have he : (leftDensity p d L y)⁻¹+(rightDensity p d y)⁻¹ =
      exp (d^2/8) * (√(2*π)*den p (d^2) L (d*y)) := by
    rw [den,show (d*y)^2/(2*d^2)=y^2/2 by field_simp,raw]
    unfold leftDensity rightDensity ell phi
    rw [show 2*(y^2/2)+d*y+d^2/4=(y+d/2)^2 by ring,
      show 2*(y^2/2)-d*y+d^2/4=(y-d/2)^2 by ring,
      show y^2/2+d*y/2-L=(y+d/2)^2/2-L-d^2/8 by ring,
      show y^2/2-d*y/2=(y-d/2)^2/2-d^2/8 by ring,
      exp_sub,exp_sub,exp_sub,show ∀ x : ℝ, -x^2/2 = -(x^2/2) by intro; ring,exp_neg,
      show -(y-d/2)^2/2 = -((y-d/2)^2/2) by ring,exp_neg]
    simp only [mul_inv_rev,inv_div]
    field_simp
  rw [kernel,overlap_eq,he,mul_inv_rev,one_div]
  have h := den_pos p (d^2) L (d*y)
  field_simp

lemma normalization (p : Params) (hξ : 0 < ξ) (L : ℝ) :
    (∫ z, kernel p ξ L z) = B p (√ξ) L / √ξ * exp (ξ/8) ∧ 0 < B p (√ξ) L / √ξ := by
  have hd := sqrt_pos.mpr hξ
  have hi := Measure.integral_comp_mul_left (kernel p ξ L) (√ξ)
  rw [abs_of_pos (by positivity : 0 < (√ξ)⁻¹),smul_eq_mul] at hi
  have e (y : ℝ) : kernel p ξ L (√ξ*y) = exp (ξ/8)*overlap p (√ξ) L y := by
    simpa only [sq_sqrt hξ.le] using reparam p hd L y
  simp_rw [e] at hi
  rw [integral_const_mul] at hi
  have hx : (∫ z, kernel p ξ L z) = B p (√ξ) L / √ξ * exp (ξ/8) := by
    unfold B
    field_simp at hi ⊢
    linarith only [hi]
  have hp : 0 < ∫ z, kernel p ξ L z := integral_pos_of_integrable_nonneg_nonzero
    (continuous_kernel _ _ _) (kernel_int _ hξ _) (fun z => (kernel_pos _ _ _ z).le)
    (kernel_pos _ _ _ 0).ne'
  rw [hx] at hp
  exact ⟨hx,(mul_pos_iff_of_pos_right (exp_pos _)).mp hp⟩

theorem normalized (p : Params) (hξ : 0 < ξ) (L : ℝ) :
    F p ξ L = log (∫ z, kernel p ξ L z) := by
  obtain ⟨he,hp⟩ := normalization p hξ L
  rw [F,he,log_mul hp.ne' (exp_pos _).ne',log_exp]
end AppendixB.Binary
