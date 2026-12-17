import EEndMiddleRay
import EEndNormal

/-! The derivative of the exact middle credit involves just a
positive first moment on the short interval between two switches. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2800000
variable {z x : ℝ}

def J (z x : ℝ) :=
  h z x*(tail x-tail (cut z x))-25*(γ x-γ (cut z x))
def corr (z x : ℝ) := 0.08*slope z*(J z x/γ x)
def i (z x : ℝ) := -0.17+0.000036-0.04*(h z x-x)^2+corr z x
def rate (z x : ℝ) := slope z/2-2.125*slope z/(w z x)^2

theorem J_nonneg (hx : Window z x) : 0 ≤ J z x := by
  obtain ⟨hc,hh,_⟩ := hx.order
  have hp : 0 ≤ ∫ t in Ioc x (cut z x), h z x-t ∂source := by
    exact setIntegral_nonneg measurableSet_Ioc (fun y hy => sub_nonneg.mpr (hy.2.trans hh))
  have hd : Disjoint (Ioc x (cut z x)) (Ioi (cut z x)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  have hv : Integrable (fun t => h z x-t) source := (integrable_const _).sub int_id
  have hs := setIntegral_union hd measurableSet_Ioi hv.integrableOn hv.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hc] at hs
  have he (b : ℝ) : (∫ t in Ioi b, h z x-t ∂source) = h z x*tail b-25*γ b := by
    rw [integral_sub (integrable_const _) int_id.integrableOn,setIntegral_const,smul_eq_mul,first,tail]
    ring
  rw [he,he] at hs
  unfold J
  linarith only [hp,hs]

theorem dh (z x : ℝ) : HasDerivAt (h z) (slope z) x := by
  refine ((((hasDerivAt_id' x).sub_const z).const_mul (slope z)).const_add
    (z+5.145+0.052*z)).congr_deriv ?_
  ring

theorem dw (z x : ℝ) : HasDerivAt (w z) (-(slope z)) x := (dh z x).const_sub _

theorem dcut (hx : Window z x) : HasDerivAt (cut z) (rate z x) x := by
  have hp : w z x ≠ 0 := by linarith [hx.gap.2.2.1]
  refine ((((dh z x).const_add (d z)).div_const 2).sub
    ((hasDerivAt_const x (2.125:ℝ)).div (dw z x) hp)).congr_deriv ?_
  unfold rate;ring

theorem w_rate (hx : Window z x) : w z x*rate z x = -slope z*(h z x-cut z x) := by
  have hp : w z x ≠ 0 := by linarith [hx.gap.2.2.1]
  unfold rate cut
  field_simp
  unfold w
  ring

theorem dJ (hx : Window z x) :
    HasDerivAt (J z) (slope z*(tail x-tail (cut z x))-(h z x-x)*γ x+
      (h z x-cut z x)*rate z x*γ (cut z x)) x := by
  have ht := (d_tail x).sub ((d_tail (cut z x)).comp x (dcut hx))
  have hg := (d_gamma x).sub ((d_gamma (cut z x)).comp x (dcut hx))
  refine (((dh z x).mul ht).sub (hg.const_mul 25)).congr_deriv ?_
  simp only [Pi.sub_apply,Function.comp_apply]
  ring

theorem dkeep (z x : ℝ) :
    HasDerivAt (fun y => keep y (h z y))
      (0.08*slope z*(h z x*tail x-25*γ x)-0.04*(h z x-x)^2*γ x) x := by
  simp_rw [keep_eq]
  have h₁ := (((dh z x).pow 2).const_add 25).mul (d_tail x)
  have h₂ := (((hasDerivAt_id' x).sub ((dh z x).const_mul 2)).const_mul 25).mul (d_gamma x)
  refine ((h₁.add h₂).const_mul _).congr_deriv ?_
  simp only [Pi.pow_apply,Pi.sub_apply]
  ring

theorem dI (hx : Window z x) : HasDerivAt (I z) (i z x*γ x) x := by
  have h₁ := ((d_tail x).const_mul (0.17-0.000036)).add (dkeep z x)
  have h₂ := ((dw z x).const_mul 0.08).mul ((d_excess (cut z x)).comp x (dcut hx))
  refine ((h₁.sub h₂).sub_const (keep (d z) (d z))).congr_deriv ?_
  simp only [Function.comp_apply,excess_eq]
  unfold i corr
  rw [add_mul _ (0.08*_ * _) (γ x),mul_assoc (0.08*_ ) _ (γ x),
    div_mul_cancel₀ _ (AppendixD.Force.gamma_pos x).ne']
  unfold J
  linarith only [congrArg (fun y => y*tail (cut z x)) (w_rate hx)]

#print axioms J_nonneg
#print axioms dI
end AppendixE.End.Ref.Mid
