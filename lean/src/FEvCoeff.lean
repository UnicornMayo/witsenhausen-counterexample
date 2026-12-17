import ESeriesHeatCenter

/-! Appendix F.2. Coefficients of the difference of the two transforms
are derivatives at zero divided by the corresponding factorials. -/
noncomputable section
namespace AppendixF.Even
open Real MeasureTheory Set Filter Topology AppendixA AppendixE AppendixE.Series
open AppendixE.Series.Thermal
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def transform (u : ℝ) := π/cos (π*u) - 1/(1/4-u^2)
def bCoeff (j : ℕ) := iteratedDeriv (2*j) transform 0 / ((2*j).factorial : ℝ)

def poleJet (s : ℝ) (n : ℕ) (u : ℝ) :=
  (s^n * (n.factorial:ℝ))/(1/2-s*u)^(n+1)

theorem pole_deriv (s : ℝ) (n : ℕ) {u : ℝ} (hu : 1/2-s*u ≠ 0) :
    HasDerivAt (poleJet s n) (poleJet s (n+1) u) u := by
  have h := (((hasDerivAt_id' u).const_mul s).const_sub (1/2)).pow (n+1)
  refine ((hasDerivAt_const u (s^n * (n.factorial:ℝ))).div h (pow_ne_zero _ hu)).congr_deriv ?_
  simp only [poleJet,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Pi.pow_apply,pow_succ]
  field_simp
  ring

theorem transform_jet (n : ℕ) :
    iteratedDeriv n transform =ᶠ[𝓝 (0:ℝ)]
      (fun u => Thermal.M n u - (poleJet 1 n u + poleJet (-1) n u)) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    filter_upwards [open_strip.mem_nhds zero_strip,K_local] with u hu hv
    have hm : 0 < 1/2-u := by linarith only [hu.2]
    have hp : 0 < 1/2+u := by linarith only [hu.1]
    rw [transform,hv,show (1:ℝ)/4-u^2 = (1/2-u)*(1/2+u) by ring]
    simp only [poleJet,pow_zero,zero_add,one_mul,neg_one_mul,sub_neg_eq_add,pow_one,
      Nat.factorial_zero,Nat.cast_one]
    rw [div_add_div _ _ hm.ne' hp.ne',show (1:ℝ)*(1/2+u)+(1/2-u)*1=1 by ring]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [open_strip.mem_nhds zero_strip] with u hu
    have hm : 1/2-1*u ≠ 0 := by linarith only [hu.2]
    have hp : 1/2-(-1)*u ≠ 0 := by linarith only [hu.1]
    exact ((K_deriv n hu).sub ((pole_deriv _ n hm).add (pole_deriv _ n hp))).deriv

theorem coefficient (j : ℕ) : bCoeff j = remCoeff (2*j) := by
  rw [bCoeff,(transform_jet (2*j)).eq_of_nhds,rem_even,secCoeff,sub_div]
  congr 1
  simp only [poleJet,mul_zero,sub_zero,one_pow,pow_mul (-1:ℝ),neg_sq,one_mul]
  rw [one_div,inv_pow,div_inv_eq_mul,
    pow_succ (2:ℝ),pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ (4:ℝ)]
  field_simp
  ring

theorem even_moment (j : ℕ) :
    (∫ t : ℝ, t^(2*j) * residual t) = ((2*j).factorial : ℝ)*bCoeff j := by
  rw [coefficient,remCoeff,mul_div_cancel₀ _ (by positivity)]

#print axioms coefficient
#print axioms even_moment
end AppendixF.Even
