import MProjectionMain
import BProjection

/-! Gaussian risks for arbitrary even measurable observation weights. -/
noncomputable section
namespace WitsExt.Gap
open MeasureTheory Set Real MainPaper.Budget
open AppendixA (phi phi_pos)
set_option maxHeartbeats 1500000

structure Weight where
  f : ℝ → ℝ
  meas : Measurable f
  even : ∀ y, f (-y) = f y
  lo : ∀ y, 0 ≤ f y
  hi : ∀ y, f y ≤ 1

def one : Weight := ⟨fun _ => 1,measurable_const,fun _ => rfl,fun _ => zero_le_one,fun _ => le_rfl⟩
def density (ρ : Weight) (z y : ℝ) := ρ.f (y-z) * phi (y-z)
def loss (ρ : Weight) (z : ℝ) (g : ℝ → ℝ) (y : ℝ) := density ρ z y * (g y-z)^2
def E (ρ : Weight) (z : ℝ) (g : ℝ → ℝ) := ∫ y, loss ρ z g y
def pair (ρ : Weight) (z s : ℝ) (i : Bool) := if i then density one s else density ρ z
def target (z s : ℝ) (i : Bool) (_ : ℝ) := if i then s else z
def B (ρ : Weight) (w d : ℝ) := Binary.harmonic (pair ρ 0 d) (target 0 d) w 1

variable {g : ℝ → ℝ} {w s z d : ℝ} (ρ : Weight)

lemma pos (z y : ℝ) : 0 ≤ density ρ z y := mul_nonneg (ρ.lo _) (phi_pos _).le
lemma den_meas (z : ℝ) : Measurable (density ρ z) := by
  have := ρ.meas
  unfold density phi
  fun_prop

lemma den_int (z : ℝ) : Integrable (density ρ z) := by
  refine (AppendixA.Tail.int_phi.comp_sub_right z).mono_nonneg
    (den_meas ρ z).aestronglyMeasurable (Filter.Eventually.of_forall (pos ρ z)) ?_
  exact Filter.Eventually.of_forall fun y => mul_le_of_le_one_left (phi_pos _).le (ρ.hi _)

theorem pair_data (z s : ℝ) : Data (pair ρ z s) (target z s) := by
  have hi (i : Bool) : Integrable (pair ρ z s i) := by cases i; exact den_int ρ z; exact den_int one s
  have hp (i : Bool) (y : ℝ) : 0 ≤ pair ρ z s i y := by cases i; exact pos ρ z y; exact pos one s y
  refine ⟨hp,hi,?_⟩
  intro i
  have ht : Integrable (total (pair ρ z s)) :=
    integrable_finsetSum Finset.univ fun i _ => hi i
  have hn (y : ℝ) : 0 ≤ total (pair ρ z s) y := Finset.sum_nonneg fun i _ => hp i y
  unfold target
  rw [memLp_two_iff_integrable_sq measurable_const.aestronglyMeasurable]
  exact (weighted_int ht hn _).mpr (ht.mul_const ((if i then s else z)^2))

theorem minimum (hw : 0 ≤ w) (d : ℝ) :
    IsLeast (Binary.prices (pair ρ 0 d) (target 0 d) w 1) (B ρ w d) :=
  Binary.harmonic_min (pair_data ρ _ _) hw zero_le_one

def term (ρ : Weight) (w d y : ℝ) :=
  (w * (ρ.f y * phi y)) * phi (y-d) / (w*(ρ.f y * phi y)+phi (y-d)) * d^2

theorem formula (w d : ℝ) : B ρ w d = ∫ y, term ρ w d y := by
  simp [B,Binary.harmonic,pair,target,density,one,term]

lemma term_int (hw : 0 ≤ w) (d : ℝ) : Integrable (term ρ w d) := by
  simpa [pair,target,density,one,term] using!
    Binary.harmonic_int (pair_data ρ 0 d) hw zero_le_one

lemma B_neg (w d : ℝ) : B ρ w (-d) = B ρ w d := by
  rw [formula,formula,← integral_neg_eq_self (term ρ w (-d)) volume]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [term,ρ.even,phi,neg_sq,show -y - -d = -(y-d) by ring]

theorem physical (z s w : ℝ) :
    Binary.harmonic (pair ρ z s) (target z s) w 1 = B ρ w |s-z| := by
  have he : B ρ w |s-z| = B ρ w (s-z) := by
    rcases le_total 0 (s-z) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,B_neg]
  rw [he,formula,Binary.harmonic,← integral_sub_right_eq_self (term ρ w (s-z)) z]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [term,pair,density,one,target,ite_true,Bool.false_eq_true,ite_false,one_mul,
    show y-z-(s-z)=y-s by ring,show (z-s)^2=(s-z)^2 by ring]

theorem centered (z : ℝ) (g : ℝ → ℝ) :
    E ρ z g = ∫ y, ρ.f y * AppendixA.riskAt g z y := by
  unfold E
  rw [← integral_add_left_eq_self (loss ρ z g) z]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [loss,density,add_sub_cancel_left,AppendixA.riskAt,AppendixA.err]
  ring

theorem full (z : ℝ) (g : ℝ → ℝ) : E one z g = AppendixA.risk g z := by
  simp [centered,one,AppendixA.risk]

lemma loss_int (hg : AppendixA.Estimator g) (z : ℝ) : Integrable (loss ρ z g) := by
  have hm := hg.measurable
  apply ((hg.int_risk z).comp_sub_right z).mono_nonneg
  · exact ((den_meas ρ z).mul ((hm.sub measurable_const).pow_const 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => mul_nonneg (pos ρ z y) (sq_nonneg _)
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [loss,density,AppendixA.riskAt,AppendixA.err,add_sub_cancel]
  rw [mul_comm ((g y-z)^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (phi_pos _).le (ρ.hi _)) (sq_nonneg _)
end WitsExt.Gap
