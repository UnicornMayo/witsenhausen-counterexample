import EFitDecay
import EFitWeight

/-! Exact expression for the excess risk at the original two-atom estimator. -/
noncomputable section
namespace AppendixE.Fit.Pair
open MeasureTheory Filter Topology Real AppendixA
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable (P : Pair)
def excess (t : ℝ) := ∫ x, phi (x-t)*(P.d^2*P.r x^2-2*P.d*t*P.r x)

theorem times {f : ℝ → ℝ} (hi : Integrable f volume) :
    Integrable (fun x => f x*P.r x) volume :=
  hi.mul_bdd (continuous_iff_continuousAt.mpr
    (fun x => (P.dr x).continuousAt)).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (P.rpos x).le]; exact P.rle x)

theorem excess_int (t : ℝ) :
    Integrable (fun x => phi (x-t)*(P.d^2*P.r x^2-2*P.d*t*P.r x)) volume := by
  have h := P.times (Tail.int_phi.comp_sub_right t)
  refine (((P.times h).const_mul (P.d^2)).sub (h.const_mul (2*P.d*t))).congr ?_
  exact .of_forall fun x => by simp only [Pi.sub_apply];ring

theorem priced_int (t : ℝ) :
    Integrable (fun x => phi (x-t)*P.r x*(P.d-x-t)) volume := by
  have h := P.times (Tail.int_phi.comp_sub_right t)
  have g := P.times ((Free.integ 1).comp_sub_right t)
  refine ((h.const_mul (P.d-2*t)).sub g).congr ?_
  exact .of_forall fun x => by simp only [Pi.sub_apply,Free.basis];ring

theorem price (t : ℝ) :
    P.excess t = P.d * (∫ x, phi (x-t)*P.r x*(P.d-x-t)) := by
  let F := fun x => P.d*(phi (x-t)*P.r x)
  let A := fun x => phi (x-t)*P.r x*(P.d-x-t)
  let B := fun x => phi (x-t)*(P.d^2*P.r x^2-2*P.d*t*P.r x)
  have h (x : ℝ) : HasDerivAt F (P.d*A x-B x) x := by
    have hz := ((Free.dphi (x-t)).comp x ((hasDerivAt_id' x).sub_const t)).mul (P.dr x)
    exact (hz.const_mul P.d).congr_deriv (by simp only [Function.comp_apply,A,B,aR,s];ring)
  have hf : Flat F := (P.mr _ (flat_phi.affine t)).scale P.d
  have he := integral_of_hasDerivAt_of_tendsto h
    (((P.priced_int t).const_mul P.d).sub (P.excess_int t))
    (hf.vanish.mono_left atBot_le_cocompact) (hf.vanish.mono_left atTop_le_cocompact)
  rw [integral_sub ((P.priced_int t).const_mul P.d) (P.excess_int t),integral_const_mul,sub_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem price_ker (t : ℝ) :
    P.excess t = P.d*(∫ x, phi x*P.r x*((P.d-x-t)*ker t x)) := by
  rw [P.price]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [shifted];ring)

#print axioms price_ker
end AppendixE.Fit.Pair

end



/-! Isolated receiver comparison and the two half-credits. -/
noncomputable section
namespace AppendixE.Fit.Law
open MeasureTheory Real AppendixA Free
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable (M : Law)
def linear (x : ℝ) := M.ν/(1+M.ν)*x
def iso := M.ν/(1+M.ν)

theorem loss_linear (t : ℝ) :
    Integrable (riskAt M.linear t) volume ∧
    risk M.linear t = (t^2+M.ν^2)/(1+M.ν)^2 := by
  let a := t^2/(1+M.ν)^2
  let b := -2*M.ν*t/(1+M.ν)^2
  let c := M.ν^2/(1+M.ν)^2
  have eq : riskAt M.linear t = fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x := by
    ext x
    unfold riskAt err linear a b c basis
    have hp := M.pos
    field_simp
    ring
  have hh : Integrable (fun x => a*basis 0 x+b*basis 1 x) volume :=
    ((integ 0).const_mul _).add ((integ 1).const_mul _)
  unfold risk;rw [eq]
  refine ⟨hh.add ((integ 2).const_mul _),?_⟩
  rw [integral_add hh ((integ 2).const_mul _),integral_add ((integ 0).const_mul _)
    ((integ 1).const_mul _)]
  have he : (∫ x, basis 2 x) = 1 := by have hm := recur 0; norm_num [mass] at hm; exact hm
  simp only [integral_const_mul,he,mass,mean,a,c]
  ring

theorem isolated :
    Integrable (fun t => risk M.linear t) M.μ ∧ (∫ t, risk M.linear t ∂M.μ) = M.iso := by
  simp_rw [(M.loss_linear _).2]
  refine ⟨M.int (by fun_prop),?_⟩
  rw [integral_div,integral_add (M.int (by fun_prop)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  change (M.ν+M.ν^2)/(1+M.ν)^2=M.ν/(1+M.ν)
  have hp := M.pos
  field_simp

theorem half :
    0.494*M.ν^2 ≤ (M.ν-M.iso)/2 ∧ (M.ν-M.iso)/2 ≤ 0.50*M.ν^2 := by
  have hp := M.pos
  have hs : M.ν ≤ 0.011 := M.small
  have hi : 0 < 1+M.ν := by linarith
  have he : (M.ν-M.iso)/2 = M.ν^2/(2*(1+M.ν)) := by unfold iso; field_simp; ring
  rw [he]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith only [sq_nonneg M.ν,mul_le_mul_of_nonneg_left hs (sq_nonneg M.ν)]
  rw [div_le_iff₀ (by positivity)]; linarith only [mul_nonneg hp (sq_nonneg M.ν)]

theorem allowance {c η : ℝ} (h : c-0.494 ≤ η) (A : ℝ) :
    M.ν/2 + A-η*M.ν^2 + M.iso/2 ≤ M.ν+A-c*M.ν^2 := by
  linarith only [M.half.1,mul_le_mul_of_nonneg_right h (sq_nonneg M.ν)]

theorem absent : M.ν/2 - 0.50*M.ν^2 ≤ M.iso/2 := by linarith only [M.half.2]

#print axioms isolated
#print axioms allowance
#print axioms absent
end AppendixE.Fit.Law
