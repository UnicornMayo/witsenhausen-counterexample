import Mathlib.Tactic.LinearCombination
import EFitSaving

/-! Lemma E.2. Expected loss is integrated over the observation, with the
true conditional displacement laws inside the likelihood. The correction
is an exact difference of integrable risks. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Real AppendixA
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace Law
variable (M : Law)
theorem density_int : Integrable (fun x => ∫ z, phi (x-z) ∂M.μ) volume := by
  let D (p : ℝ × ℝ) := phi (p.2-p.1)
  have h : Integrable D (M.μ.prod volume) := by
    rw [integrable_prod_iff (show Measurable D by unfold D phi; fun_prop).aestronglyMeasurable]
    refine ⟨.of_forall fun z => Tail.int_phi.comp_sub_right z,?_⟩
    simp only [D,Real.norm_of_nonneg (phi_pos _).le,integral_sub_right_eq_self]
    exact integrable_const _
  exact h.integral_prod_right

theorem loss_diff (x a b : ℝ) :
    (∫ z, (z-a)^2*phi (x-z) ∂M.μ) - (∫ z, (z-b)^2*phi (x-z) ∂M.μ) =
      (a^2-b^2)*(∫ z, phi (x-z) ∂M.μ)-2*(a-b)*(∫ z, z*phi (x-z) ∂M.μ) := by
  rw [← integral_sub (M.int (by unfold phi;fun_prop)) (M.int (by unfold phi;fun_prop)),
    ←integral_const_mul,←integral_const_mul,←integral_sub (M.int (by unfold phi;fun_prop))
    (M.int (by unfold phi;fun_prop))]
  exact integral_congr_ae (.of_forall fun z => by ring)

theorem loss_int {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 8.5) :
    Integrable (fun x => ∫ z, (z-g x)^2*phi (x-z) ∂M.μ) volume := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1-g p.2)^2*phi (p.2-p.1)) := by unfold phi; fun_prop
  apply (M.density_int.const_mul (81:ℝ)).mono_nonneg
    hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (.of_forall fun x => integral_nonneg fun z => mul_nonneg (sq_nonneg _) (phi_pos _).le)
  refine .of_forall fun x => ?_
  rw [←integral_const_mul]
  apply integral_mono_ae (M.int (f:=fun z => (z-g x)^2*phi (x-z)) (by unfold phi;fun_prop)) (M.int (by unfold phi;fun_prop))
  filter_upwards [M.support] with z hz
  apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
  have hi : |z-g x| ≤ 9 := by linarith [hb x,abs_sub z (g x)]
  nlinarith [sq_abs (z-g x),abs_nonneg (z-g x)]

end Law

namespace Pair
variable (P : Pair) (M N : Law)
def loss (g : ℝ → ℝ) (x : ℝ) :=
  P.m*(∫ z, (z-g x)^2*phi (x-z) ∂M.μ) +
  P.n*(∫ z, (P.d-z-g x)^2*phi (x-(P.d-z)) ∂N.μ)

theorem loss_sub (g f : ℝ → ℝ) (x : ℝ) :
    P.loss M N g x - P.loss M N f x =
      (g x^2-f x^2) * P.mass M N x - 2*(g x-f x)*P.raw M N x := by
  unfold loss mass raw
  simp_rw [P.rev_phi,show ∀ t z : ℝ, (P.d-z-t)^2 = (z-(P.d-t))^2 by intro t z;ring,
    sub_mul P.d _ (phi _)]
  rw [integral_sub (N.int (by unfold phi;fun_prop)) (N.int (by unfold phi;fun_prop)),integral_const_mul]
  linear_combination P.m*M.loss_diff x (g x) (f x) +
    P.n*N.loss_diff (P.d-x) (P.d-g x) (P.d-f x)

theorem loss_identity (g : ℝ → ℝ) (x : ℝ) :
    P.loss M N g x - P.loss M N (P.fit M N) x =
    P.mass M N x * (P.fit M N x - g x)^2 := by
  have h : P.mass M N x * P.fit M N x = P.raw M N x :=
    mul_div_cancel₀ _ (P.mass_pos M N x).ne'
  rw [P.loss_sub,←h]; ring

theorem atom_int : Integrable (P.loss M N P.atom) volume := by
  have hm : Measurable P.atom :=
    (continuous_iff_continuousAt.mpr (fun x => ((P.dr x).const_mul P.d).continuousAt)).measurable
  have ha (x : ℝ) : 0 ≤ P.atom x ∧ P.atom x ≤ P.d :=
    ⟨mul_nonneg P.pd.le (P.rpos _).le,mul_le_of_le_one_right P.pd.le (P.rle x)⟩
  have hl := M.loss_int hm (fun x => abs_le.mpr ⟨by linarith [(ha x).1],(ha x).2.trans P.hi⟩)
  have hr := N.loss_int (g:=fun y => P.d-P.atom (P.d-y)) (by fun_prop)
    (fun y => abs_le.mpr (by constructor <;> linarith [(ha (P.d-y)).1,(ha (P.d-y)).2,P.hi]))
  apply ((hl.const_mul P.m).add ((hr.comp_sub_left P.d).const_mul P.n)).congr
  refine .of_forall fun x => ?_
  simp only [loss,Pi.add_apply,P.rev_phi,sub_sub_cancel]
  congr 2
  exact integral_congr_ae (.of_forall fun z => by ring)

theorem refit :
    Integrable (P.loss M N P.atom) volume ∧ Integrable (P.loss M N (P.fit M N)) volume ∧
    (∫ x, P.loss M N P.atom x) - (∫ x, P.loss M N (P.fit M N) x) ≤
      (1.234 + 0.15*max 0 (P.d-7.34))*(P.m*M.ν^2+P.n*N.ν^2) := by
  have h := P.save M N
  have h₀ := P.atom_int M N
  have he (x : ℝ) : P.loss M N P.atom x - P.loss M N (P.fit M N) x = P.gain M N x :=
    P.loss_identity M N P.atom x
  have hi : Integrable (P.loss M N (P.fit M N)) volume :=
    (h₀.sub h.1).congr (.of_forall fun x => by rw [Pi.sub_apply,←he,sub_sub_cancel])
  refine ⟨h₀,hi,?_⟩
  rw [←integral_sub h₀ hi]
  simp_rw [he]
  exact h.2

#print axioms refit
#print axioms loss_identity
end Pair
end AppendixE.Fit
