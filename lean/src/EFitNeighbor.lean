import EFitRefit
import EFitRisk

/-! The pairwise cost decomposition. After taking off half the cost of
a linear estimator at each endpoint, one obtains exactly the two
allowances for adjoining groups. -/
noncomputable section
namespace AppendixE.Fit.Pair
open MeasureTheory Filter Real AppendixA
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

variable (P : Pair) (M N : Law)
def single (x : ℝ) := ∫ z, (z-P.atom x)^2*phi (x-z) ∂M.μ
def priceMean := ∫ z, P.excess z ∂M.μ

theorem simple (z : ℝ) : (∫ x, (z-P.atom x)^2 * phi (x-z)) = z^2+P.excess z := by
  have he (x : ℝ) : (z-P.atom x)^2*phi (x-z) =
      z^2*phi (x-z)+phi (x-z)*(P.d^2*P.r x^2-2*P.d*z*P.r x) := by unfold atom; ring
  simp_rw [he]
  rw [integral_add ((Tail.int_phi.comp_sub_right _).const_mul _) (P.excess_int z),
    integral_const_mul,integral_sub_right_eq_self,phi_integral,mul_one]
  rfl

theorem atom_meas : Measurable P.atom :=
  (continuous_iff_continuousAt.mpr (fun x => ((P.dr x).const_mul P.d).continuousAt)).measurable

theorem single_int : Integrable (P.single M) volume :=
  M.loss_int P.atom_meas fun x => abs_le.mpr
    ⟨le_trans (by norm_num) (mul_nonneg P.pd.le (P.rpos x).le),
    (mul_le_of_le_one_right P.pd.le (P.rle x)).trans P.hi⟩

theorem single_mean : Integrable P.excess M.μ ∧ (∫ x, P.single M x) = M.ν+P.priceMean M := by
  let F (p : ℝ × ℝ) := (p.1-P.atom p.2)^2*phi (p.2-p.1)
  have hi : Integrable F (M.μ.prod volume) := by
    have h := P.atom_meas
    have hf : Measurable F := by unfold F phi;fun_prop
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    refine ⟨.of_forall fun _ => M.int (by dsimp only [F];unfold phi;fun_prop),?_⟩
    have hn (z x : ℝ) : 0 ≤ F (z,x) := mul_nonneg (sq_nonneg _) (phi_pos _).le
    simp_rw [Real.norm_of_nonneg (hn _ _)]
    exact P.single_int M
  have ht : Integrable (fun z => z^2) M.μ := M.int (by fun_prop)
  have hb : Integrable (fun z => z^2+P.excess z) M.μ := by
    simp_rw [←P.simple]
    exact hi.integral_prod_left
  have hh : Integrable P.excess M.μ :=
    (hb.sub ht).congr (.of_forall fun z => by simp only [Pi.sub_apply,add_sub_cancel_left])
  refine ⟨hh,?_⟩
  unfold single
  rw [← integral_prod_symm F hi,integral_prod F hi]
  simp_rw [F,P.simple]
  exact integral_add ht hh

theorem decomposition : (∫ x, P.loss M N P.atom x) =
    P.m*(M.ν+P.priceMean M)+P.n*(N.ν+P.rev.priceMean N) := by
  have he (x : ℝ) : P.loss M N P.atom x = P.m*P.single M x + P.n*P.rev.single N (P.d-x) := by
    unfold loss single
    congr 2
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    simp only [atom,P.rev_phi,P.rev_r,s,show P.rev.d = P.d from rfl];ring
  simp_rw [he]
  rw [integral_add ((P.single_int M).const_mul _) (((P.rev.single_int N).comp_sub_left P.d).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self,
    (P.single_mean M).2,(P.rev.single_mean N).2]

def fee (η : ℝ) := M.ν/2+P.priceMean M-η*M.ν^2

theorem adjacent {η ζ : ℝ} (hη : 1.234+0.15*h P.d-0.494 ≤ η)
    (hζ : 1.234+0.15*h P.d-0.494 ≤ ζ) (g : ℝ → ℝ) (hi : Integrable (P.loss M N g) volume) :
    P.m*P.fee M η + P.n*P.rev.fee N ζ + (P.m*M.iso + P.n*N.iso)/2 ≤
      ∫ x, P.loss M N g x := by
  have hl : (∫ x, P.loss M N (P.fit M N) x) ≤ ∫ x, P.loss M N g x := by
    apply integral_mono (P.refit M N).2.1 hi
    intro x
    rw [← sub_nonneg,P.loss_identity]
    exact mul_nonneg (P.mass_pos M N x).le (sq_nonneg _)
  have hb := (P.refit M N).2.2
  rw [P.decomposition] at hb
  unfold fee
  unfold h at *
  linarith only [hb,hl,mul_le_mul_of_nonneg_left (M.allowance hη (P.priceMean M)) P.pm.le,
    mul_le_mul_of_nonneg_left (N.allowance hζ (P.rev.priceMean N)) P.pn.le]

#print axioms adjacent
end AppendixE.Fit.Pair
