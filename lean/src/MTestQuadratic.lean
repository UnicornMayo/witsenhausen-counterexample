import MTestTower

/-! Quadratic coefficients in physical observation coordinates. The
coefficients a and b below already include the reference density. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA AppendixE.Series Finset
set_option maxHeartbeats 1600000

theorem zero_estimator : Estimator (fun _ => 0) :=
  ⟨measurable_const,0,le_rfl,fun _ => by simp⟩

namespace Test
variable (T : Test)

def a (y : ℝ) := T.ρ y * ψ T.j (y-T.t)
def b (y : ℝ) := T.t * T.a y + (T.j:ℝ) * (T.ρ y * ψ (T.j-1) (y-T.t))
def offset := rows T (fun _ => 0) T.j T.t
def point (y z : ℝ) := T.offset y - (2*T.b y*z - T.a y*z^2)

lemma meas_aux (n : ℕ) : Measurable (fun y => T.ρ y * ψ n (y-T.t)) :=
  T.meas.mul ((continuous_iff_continuousAt.mpr (fun y => (dpsi n y).continuousAt)).measurable.comp
    (measurable_id.sub_const T.t))

lemma a_meas : Measurable T.a := T.meas_aux _
lemma b_meas : Measurable T.b :=
  (T.a_meas.const_mul _).add ((T.meas_aux _).const_mul _)

theorem point_eq (g : ℝ → ℝ) (y : ℝ) : T.point y (g y) = rows T g T.j T.t y := by
  simp only [point,offset,b,a,rows,Pi.add_apply,Pi.sub_apply,raise,wave]
  ring

theorem point_int {g : ℝ → ℝ} (hg : Estimator g) :
    Integrable (fun y => T.point y (g y)) := by
  simp_rw [T.point_eq g]
  exact (T.tower hg).int _ _

theorem value_eq {g : ℝ → ℝ} (hg : Estimator g) :
    T.value g = ∫ y, T.point y (g y) := by
  simp_rw [value,T.derivatives hg,T.point_eq g]
  rfl

end Test

variable {ι : Type*} [Fintype ι] (T : ι → Test) (α : ι → ℝ)

def attainable := {v : ι → ℝ | ∃ g : ℝ → ℝ, Estimator g ∧ v = fun i => (T i).value g}
def objective (g : ℝ → ℝ) := ∑ i, α i * (T i).value g
def base := objective T α (fun _ => 0)
def A (y : ℝ) := ∑ i, α i * (T i).a y
def B (y : ℝ) := ∑ i, α i * (T i).b y
def C₂ (y : ℝ) := A T α y / phi y
def C₁ (y : ℝ) := B T α y / phi y

theorem A_meas : Measurable (A T α) :=
  Finset.measurable_fun_sum _ fun i _ => (T i).a_meas.const_mul _
theorem B_meas : Measurable (B T α) :=
  Finset.measurable_fun_sum _ fun i _ => (T i).b_meas.const_mul _

def scalarRow (g : ℝ → ℝ) (y : ℝ) := ∑ i, α i * (T i).point y (g y)

theorem scalar_int {g : ℝ → ℝ} (hg : Estimator g) : Integrable (scalarRow T α g) :=
  integrable_finsetSum univ fun i _ => ((T i).point_int hg).const_mul _

theorem scalar_eq {g : ℝ → ℝ} (hg : Estimator g) :
    (∫ y, scalarRow T α g y) = objective T α g := by
  unfold scalarRow objective
  rw [integral_finsetSum univ (fun i _ => ((T i).point_int hg).const_mul (α i))]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,(T i).value_eq hg]

theorem scalar_difference (g : ℝ → ℝ) :
    (fun y => 2*B T α y*g y - A T α y*(g y)^2) =
      scalarRow T α (fun _ => 0) - scalarRow T α g := by
  funext y
  simp only [B,A,scalarRow,Pi.sub_apply,mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold Test.point; ring

theorem difference_int {g : ℝ → ℝ} (hg : Estimator g) :
    Integrable (fun y => 2*B T α y*g y - A T α y*(g y)^2) := by
  rw [scalar_difference]
  exact (scalar_int T α zero_estimator).sub (scalar_int T α hg)

theorem difference {g : ℝ → ℝ} (hg : Estimator g) :
    (∫ y, 2*B T α y*g y - A T α y*(g y)^2) = base T α - objective T α g := by
  rw [scalar_difference,Pi.sub_def,integral_sub (scalar_int T α zero_estimator) (scalar_int T α hg),
    scalar_eq T α zero_estimator,scalar_eq T α hg]
  rfl

theorem expansion {g : ℝ → ℝ} (hg : Estimator g) :
    Integrable (fun y => (C₂ T α y * g y ^ 2 - 2*C₁ T α y*g y)*phi y) ∧
    objective T α g = base T α + ∫ y, (C₂ T α y * g y ^ 2 - 2*C₁ T α y*g y)*phi y := by
  have h (y : ℝ) :
      (C₂ T α y * g y ^ 2 - 2*C₁ T α y*g y)*phi y =
        -(2*B T α y*g y - A T α y*(g y)^2) := by
    have hp := phi_pos y
    unfold C₂ C₁
    field_simp
    ring
  simp_rw [h]
  exact ⟨(difference_int T α hg).neg,by rw [integral_neg,difference T α hg]; ring⟩
end MainPaper.Gaussian
