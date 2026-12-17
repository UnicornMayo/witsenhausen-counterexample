import EEndMiddle

/-! Closed forms for the reference tail integrals and the fitted
second moment on a reference cell. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set AppendixD.Bayes NormalTail
set_option maxHeartbeats 2200000

theorem d_tail (x : ℝ) : HasDerivAt tail (-γ x) x := by
  rw [show tail = fun t => 1-G t by funext t; exact tail_compl _]
  exact (stateLaw.derivative x).const_sub 1

theorem d_gamma (x : ℝ) : HasDerivAt γ (-(x/25)*γ x) x := by
  have he : γ = fun y => γ x*exp ((x^2-y^2)/50) := funext (gamma_ratio x)
  nth_rw 1 [he]
  refine (((((hasDerivAt_id' x).pow 2).const_sub (x^2)).div_const 50).exp.const_mul (γ x)).congr_deriv ?_
  simp only [Pi.pow_apply,sub_self,zero_div,exp_zero]
  ring

theorem keep_eq (p y : ℝ) :
    keep p y = 0.04*((25+y^2)*tail p+25*(p-2*y)*γ p) := by
  have h := Late.formula p (y-p)
  rw [add_sub_cancel,←tail_eq] at h
  unfold γ AppendixD.Force.gamma
  rw [AppendixD.Switch.phi_eq,h]
  ring

theorem int_id : Integrable (fun x => x) source := by simpa using first_int 0

theorem first (x : ℝ) : (∫ y in Ioi x, y ∂source) = 25*γ x := by
  have he : (∫ y in Ioi x, y ∂source) =
      ∫ y, y ∂AppendixD.Force.right (5*(x/5)) := by
    rw [show 5*(x/5)=x by ring,AppendixD.Force.right,AppendixD.Force.gamma_int measurableSet_Ioi,
      AppendixD.Force.gamma_int measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  rw [he,AppendixD.Force.tail_int]
  have h (t : ℝ) : 5*t*φ t = 5*raw 1 t := by unfold raw;ring
  simp_rw [h]
  rw [integral_const_mul,(NormalTail.moments _).1]
  unfold γ AppendixD.Force.gamma
  rw [AppendixD.Switch.phi_eq]
  ring

theorem excess_eq (x : ℝ) : excess x = 25*γ x-x*tail x := by
  rw [excess,integral_sub int_id.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,first,tail,mul_comm x]

theorem d_excess (x : ℝ) : HasDerivAt excess (-tail x) x := by
  rw [show excess = fun y => 25*γ y-y*tail y by funext _;exact excess_eq _]
  refine (((d_gamma x).const_mul _).sub ((hasDerivAt_id' x).mul (d_tail x))).congr_deriv ?_
  ring

theorem join (z : ℝ) (f : ℝ → ℝ) (hf : Integrable f source) :
    (∫ y, f y ∂group z)+(∫ y in Ioi (right z), f y ∂source) = ∫ y in Ioi (left z), f y ∂source := by
  have hd : Disjoint (Ioc (left z) (right z)) (Ioi (right z)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  rw [group,←setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn,
    Ioc_union_Ioi_eq_Ioi (ordered z).le]

theorem mean_eq (z : ℝ) : b z = 25*(γ (left z)-γ (right z))/M z := by
  have he := join z (fun y => y) int_id
  rw [first,first] at he
  rw [b]
  congr 1
  linarith

def variance (z : ℝ) :=
  25+(25*(left z*γ (left z)-right z*γ (right z)))/M z-(b z)^2

theorem variance_eq (z : ℝ) : (∫ y, (y-b z)^2 ∂group z) = M z*variance z := by
  have ht := join z _ (AppendixD.Force.shift_int (b z))
  have hu : 0.04*(∫ y, (y-b z)^2 ∂group z) = keep (left z) (b z)-keep (right z) (b z) := by
    unfold keep
    linarith only [ht]
  rw [keep_eq,keep_eq] at hu
  have hv := mean_eq z
  rw [eq_div_iff (m_pos z).ne'] at hv
  unfold variance
  rw [mul_sub,mul_add,mul_div_cancel₀ _ (m_pos z).ne']
  linarith only [hu,congrArg (fun x => x*b z) hv,
    congrArg (fun x => x*(25+(b z)^2)) (mass_tail z)]

theorem variance_pos (z : ℝ) : 0 ≤ variance z := by
  apply nonneg_of_mul_nonneg_right _ (m_pos z)
  rw [←variance_eq]
  exact integral_nonneg fun _ => sq_nonneg _

theorem P_eq (z : ℝ) : P z = (k z)^2*(M z*variance z) := by
  unfold P v
  simp_rw [mul_pow]
  rw [integral_const_mul,variance_eq]

theorem u_eq (z : ℝ) : u z = (k z)^2*variance z := by
  rw [u,P_eq,div_eq_iff (m_pos z).ne']
  ring

#print axioms u_eq
#print axioms first
end AppendixE.End.Ref.Mid
