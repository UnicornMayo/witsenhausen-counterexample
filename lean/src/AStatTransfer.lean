import AStatPrimitive
import AStatAngle
import AStatWeight

/-! The nonnegative Gaussian half-line is parametrized by y²/2−R.
The square root in F vanishes off the change-of-variable image. -/
noncomputable section
namespace AppendixA.Stationary
open Real MeasureTheory Set
set_option maxHeartbeats 2000000

lemma F_nonneg {S : ℝ} (hs : 1 ≤ S) (R z : ℝ) : 0 ≤ F R S z :=
  div_nonneg (sqrt_nonneg _) (Q_pos hs z).le

theorem F_integral {R S c : ℝ} (hs : 1 ≤ S) (hr : S/2 ≤ R) (hc : c = 2*S-1) :
    Integrable (F R S) ∧
    (∫ z, F R S z) ≤ √R * (π / √(c*(c+statKappa))) := by
  subst c
  have h1 : 1 ≤ 2*S-1 := by linarith
  obtain ⟨hi,he⟩ := primitive_integral h1
  have bound := hi.const_mul (2*√R)
  have hF : Integrable (F R S) := by
    have hcc : Continuous (F R S) := by
      unfold F
      exact Continuous.div (by fun_prop) (by unfold Q; fun_prop) (fun x => (Q_pos hs x).ne')
    apply bound.mono' hcc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (F_nonneg hs R z)]
      exact (le_add_of_nonneg_right (F_nonneg hs R (-z))).trans (pair_bound hs hr z)
  refine ⟨hF,?_⟩
  have hcompare := integral_mono (hF.add hF.comp_neg) bound (pair_bound hs hr)
  simp only [Pi.add_apply] at hcompare
  rw [integral_add hF hF.comp_neg,integral_neg_eq_self,integral_const_mul,he] at hcompare
  linarith only [hcompare,mul_le_mul_of_nonneg_left (angular h1) (sqrt_nonneg R)]

def M (r K y : ℝ) := exp (2*(r-y^2/2))+y^2/2-K
def W (r K y : ℝ) := y^2 * (exp (-y^2/2) / √(2*π)) / M r K y
def coord (R y : ℝ) := y^2/2-R

lemma Q_factor {r K w S R : ℝ} (hs : S = exp (2*w))
    (hS : S = 1+(r-K)-w) (hR : R = r-w) (y : ℝ) :
    Q S (coord R y) = exp (coord R y) * M r K y := by
  have he : S * exp (-coord R y) = exp (coord R y) * exp (2*(r-y^2/2)) := by
    rw [hs,← exp_add,← exp_add]
    congr 1
    unfold coord
    linarith
  rw [Q,he,M]
  have hb : S-1+coord R y = y^2/2-K := by unfold coord; linarith
  rw [hb]
  ring

lemma W_pos_eq {r K w S R : ℝ} (hs : S = exp (2*w))
    (hS : S = 1+(r-K)-w) (hR : R = r-w) {y : ℝ} (hy : 0 < y) :
    |y| • (exp (-R) / √π * F R S (coord R y)) = W r K y := by
  have hsqrt : √(R+coord R y) = y/√2 := by
    rw [show R+coord R y = y^2/2 by unfold coord; ring,sqrt_div (by positivity),sqrt_sq hy.le]
  have he : exp (-R) = exp (-y^2/2) * exp (coord R y) := by
    rw [← exp_add]; congr 1
    unfold coord; ring
  rw [smul_eq_mul, abs_of_pos hy,F,hsqrt,Q_factor hs hS hR,he,W,sqrt_mul (by norm_num)]
  field_simp

lemma coord_deriv (R : ℝ) (y : ℝ) (_ : y ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt (coord R) y (Ioi 0) y := by
  apply HasDerivAt.hasDerivWithinAt
  unfold coord
  convert ((((hasDerivAt_id' y).pow 2).div_const 2).sub_const R) using 1 <;> try rfl
  norm_num

lemma coord_inj (R : ℝ) : InjOn (coord R) (Ioi 0) := by
  intro x hx y hy h
  unfold coord at h
  exact (sq_eq_sq₀ (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le).mp (by linarith)

lemma coord_outside {R z : ℝ} (hz : z ∉ coord R '' Ioi 0) : R+z ≤ 0 := by
  by_contra! h
  apply hz
  refine ⟨√(2*(R+z)),mem_Ioi.mpr (by positivity),?_⟩
  rw [coord,sq_sqrt (by positivity)]
  ring

theorem transfer {r K w S R : ℝ} (hs : S = exp (2*w))
    (hS : S = 1+(r-K)-w) (hR : R = r-w) (hi : Integrable (F R S)) :
    Integrable (W r K) ∧ (∫ y, W r K y) = 2 * (exp (-R) / √π * ∫ z, F R S z) := by
  let g := fun z => exp (-R) / √π * F R S z
  have hg : Integrable g := hi.const_mul _
  have hpoint : EqOn (fun y => |y| • g (coord R y)) (W r K) (Ioi 0) :=
    fun _ h => W_pos_eq hs hS hR (mem_Ioi.mp h)
  have hp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (coord_deriv R) (coord_inj R) g).mp hg.integrableOn
  obtain ⟨hw,he⟩ := even_int (f:=W r K) (fun x => by simp only [W,M,neg_sq])
    (hp.congr_fun hpoint measurableSet_Ioi)
  have hz : ∫ z in coord R '' Ioi 0, g z = ∫ z, g z := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
      simp [g,F,sqrt_eq_zero_of_nonpos (coord_outside h)]
  refine ⟨hw,?_⟩
  rw [he,← setIntegral_congr_fun measurableSet_Ioi hpoint, ←
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (coord_deriv R) (coord_inj R) g, hz]
  unfold g
  rw [integral_const_mul]

#print axioms F_integral
#print axioms transfer
end AppendixA.Stationary
