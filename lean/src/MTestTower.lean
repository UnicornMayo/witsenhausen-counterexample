import MTestData
import MKernelConvolution

/-! A tower is a sequence of integrands whose integrals are successive
derivatives. Multiplication by the shifted action is handled before
integration, so the resulting functions remain local in g(y). -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA AppendixE.Series
set_option maxHeartbeats 1500000

abbrev Rows := ℕ → ℝ → ℝ → ℝ

def total (k : Rows) (j : ℕ) (s : ℝ) := ∫ y, k j s y

structure Tower (k : Rows) : Prop where
  int : ∀ j s, Integrable (k j s)
  step : ∀ j s, HasDerivAt (total k j) (total k (j+1) s) s

def raise (k : Rows) : Rows := fun j s y => s*k j s y + (j:ℝ)*k (j-1) s y

namespace Tower
variable {k l : Rows} (hk : Tower k) (hl : Tower l)
include hk

theorem raise_eq (j : ℕ) (s : ℝ) :
    total (raise k) j s = s*total k j s + (j:ℝ)*total k (j-1) s := by
  unfold total raise
  rw [integral_add ((hk.int j s).const_mul _) ((hk.int (j-1) s).const_mul _),
    integral_const_mul,integral_const_mul]

theorem mul_action : Tower (raise k) := by
  refine ⟨fun j s => ((hk.int j s).const_mul _).add ((hk.int (j-1) s).const_mul _),?_⟩
  intro j s
  rw [show total (raise k) j = _ from funext (hk.raise_eq j),hk.raise_eq]
  refine (((hasDerivAt_id' s).fun_mul (hk.step j s)).add
    ((hk.step (j-1) s).const_mul (j:ℝ))).congr_deriv ?_
  cases j <;> simp <;> ring

theorem all (j : ℕ) : iteratedDeriv j (total k 0) = total k j := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun s => (hk.step j s).deriv

include hl
theorem add : Tower (k+l) := by
  have eq (j : ℕ) : total (k+l) j = total k j + total l j :=
    funext fun s => integral_add (hk.int j s) (hl.int j s)
  refine ⟨fun j s => (hk.int j s).add (hl.int j s),fun j s => ?_⟩
  rw [eq,eq]
  exact (hk.step j s).add (hl.step j s)

theorem sub : Tower (k-l) := by
  have eq (j : ℕ) : total (k-l) j = total k j - total l j :=
    funext fun s => integral_sub (hk.int j s) (hl.int j s)
  refine ⟨fun j s => (hk.int j s).sub (hl.int j s),fun j s => ?_⟩
  rw [eq,eq]
  exact (hk.step j s).sub (hl.step j s)
end Tower

def wave (T : Test) (f : ℝ → ℝ) : Rows := fun j s y => T.ρ y*f y*ψ j (y-s)

lemma Test.wave_tower (T : Test) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C*(1+y^2)) : Tower (wave T f) := by
  obtain ⟨C,hC,h⟩ := hb
  have hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |T.ρ y*f y| ≤ K*(1+y^2) := by
    refine ⟨C,hC,fun y => ?_⟩
    rw [abs_mul,abs_of_nonneg (T.lo y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (T.hi y)).trans (h y)
  exact ⟨Kernel.conv_int (T.meas.mul hf) hg,Kernel.conv_deriv (T.meas.mul hf) hg⟩

def rows (T : Test) (g : ℝ → ℝ) :=
  wave T (fun y => (g y)^2) - (raise (wave T g) + raise (wave T g)) +
    raise (raise (wave T (fun _ => 1)))

lemma Test.tower (T : Test) {g : ℝ → ℝ} (hg : Estimator g) : Tower (rows T g) := by
  obtain ⟨K,hK,hg'⟩ := hg.err_sq 0
  simp only [err,zero_add,sub_zero] at hg'
  have h1 : Tower (wave T (fun _ => 1)) := by
    apply T.wave_tower measurable_const
    exact ⟨1,zero_le_one,fun y => by rw [abs_one,one_mul]; linarith [sq_nonneg y]⟩
  have h2 : Tower (wave T g) := by
    apply T.wave_tower hg.measurable
    refine ⟨K+1,by positivity,fun y => abs_le.mpr ⟨?_,?_⟩⟩ <;>
      linarith only [hg' y,sq_nonneg y,sq_nonneg (g y),sq_nonneg (g y-1),sq_nonneg (g y+1)]
  have h3 : Tower (wave T (fun y => g y^2)) :=
    T.wave_tower (hg.measurable.pow_const _) ⟨K,hK,
      fun y => by rw [abs_of_nonneg (sq_nonneg _)]; exact hg' y⟩
  exact (h3.sub (h2.mul_action.add h2.mul_action)).add h1.mul_action.mul_action

lemma Test.at_zero (T : Test) (g : ℝ → ℝ) : weighted T.ρ g = total (rows T g) 0 := by
  funext s
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [rows,raise,wave,ψ,H]
  ring

theorem Test.derivatives (T : Test) {g : ℝ → ℝ} (hg : Estimator g) (j : ℕ) :
    iteratedDeriv j (weighted T.ρ g) = total (rows T g) j := by
  rw [T.at_zero]
  exact (T.tower hg).all j
end MainPaper.Gaussian
