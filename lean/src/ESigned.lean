import EStateLaw
import EEndScalar

/-! The signed Gaussian switch debit. The unconstrained step controls
every clipped prediction, including a reference exactly on the boundary. -/
noncomputable section
namespace AppendixE
open Real MeasureTheory Set AppendixD.Force End
set_option maxHeartbeats 2300000

def gain (a g r x : ℝ) := g*(G x-G a)+r*End.D γ x a
def charge (a g r : ℝ) := γ a*g^2/(2*(r-a*g/75))

variable {r g a l u x : ℝ}

theorem gain_step (hr : 0 < r) (g a : ℝ) :
    -gain a g r (a-g/r) =
    (g^2/r) * ∫ t in (0:ℝ)..1, (1-t)*γ (a-t*g/r) := by
  let line (t : ℝ) := a-t*g/r
  have hd (t : ℝ) : HasDerivAt (fun t => gain a g r (line t))
      (-(g^2/r) * ((1-t)*γ (line t))) t := by
    have hl : HasDerivAt line (-(g/r)) t :=
      ((((hasDerivAt_id' t).mul_const g).div_const r).const_sub a).congr_deriv (by ring)
    refine (((((stateLaw.derivative _).comp t hl).sub_const (G a)).const_mul g).add
      (((stateLaw.diffD a _).comp t hl).const_mul r)).congr_deriv ?_
    unfold line
    field_simp
    ring
  have ht : Continuous (fun t => -(g^2/r)*((1-t)*γ (line t))) := by
    have hc : Continuous line := by unfold line; fun_prop
    exact continuous_const.mul ((continuous_const.sub continuous_id').mul (gammaCont.comp hc))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => hd t) (ht.intervalIntegrable _ _)
  have h0 : gain a g r a = 0 := by simp [gain,End.D]
  rw [intervalIntegral.integral_const_mul] at he
  simp only [line,one_mul,zero_mul,zero_div,sub_zero,h0] at he
  linarith only [he]

theorem gain_debit (hr : 0 < r) (hp : 0 < r-a*g/75) :
    -gain a g r (a-g/r) ≤ charge a g r := by
  let u := a*g/(25*r)
  have hu : u < 3 := (div_lt_iff₀ (by positivity : 0 < 25*r)).mpr (by linarith)
  have hd (t : ℝ) : γ (a-t*g/r) ≤ γ a * exp (t*u) := by
    rw [gamma_ratio a (a-t*g/r)]
    apply mul_le_mul_of_nonneg_left _ (gamma_pos a).le
    rw [exp_le_exp]
    have he : (a^2-(a-t*g/r)^2)/50 = t*u-(t*g/r)^2/50 := by
      unfold u
      ring
    rw [he]
    exact sub_le_self _ (by positivity)
  have h₁ : Continuous (fun t => (1-t)*γ (a-t*g/r)) := by
    apply Continuous.mul (by fun_prop)
    exact gammaCont.comp (show Continuous (fun t => a-t*g/r) by fun_prop)
  have h₂ : Continuous (fun t => γ a*((1-t)*exp (t*u))) := by fun_prop
  have ht := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (h₁.intervalIntegrable 0 1)
    (h₂.intervalIntegrable 0 1) fun t ht => by
      rw [mul_left_comm (γ a)]
      exact mul_le_mul_of_nonneg_left (hd t) (sub_nonneg.mpr ht.2)
  rw [intervalIntegral.integral_const_mul] at ht
  have he := ht.trans (mul_le_mul_of_nonneg_left (triangle_bound hu) (gamma_pos a).le)
  rw [gain_step hr]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g^2/r)).trans_eq ?_
  unfold u charge
  have hne : 3-a*g/(25*r) ≠ 0 := (sub_pos.mpr hu).ne'
  field_simp
  ring

theorem signed_debit (hr : 0 < r) (hp : 0 < r-a*g/75) (hx : x ∈ Icc l u) :
    r*End.D γ x (End.proj l u a g r) - charge a g r ≤ gain a g r x := by
  let h := End.proj l u a g r
  let y := a-g/r
  have he : g + r*(y-a) = 0 := by unfold y; field_simp; ring
  have ht (v : ℝ) : gain a g r v = gain a g r y + r*End.D γ v y := by
    unfold gain
    rw [stateLaw.addD a y v]
    linear_combination (G v-G y)*he
  have hs := stateLaw.sign (proj_sign (a:=a) (g:=g) hr hx)
  have ha : 0 ≤ (g+r*(h-a))*(G x-G h) := hs
  have hz : gain a g r x = gain a g r h + r*End.D γ x h + (g+r*(h-a))*(G x-G h) := by
    unfold gain
    rw [stateLaw.addD a h x]
    ring
  rw [hz,ht h]
  have hb : -gain a g r y ≤ charge a g r := gain_debit hr hp
  change r*End.D γ x h - _ ≤ _
  linarith only [ha,hb,mul_nonneg hr.le (distance_pos h y)]

#print axioms signed_debit
end AppendixE
