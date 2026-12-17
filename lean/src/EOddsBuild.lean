import EOddsRegular
import EOddsHeat

/-! Construct the mass primitive from the exact price. The active
polynomial alone carries the changing log mass ratio. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank End.Ref
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

def χ (z d L : ℝ) := End.Heat.alpha d L - alpha z - 2*Price.eta d*u z
def W (z d L t : ℝ) := Price.eta d*u z^2 + χ z d L*t^2 +
    End.Heat.beta d L*(t^3-3*u z*t) - 2*Price.rate L*t^4 -
    0.625*(2*χ z d L*t+3*End.Heat.beta d L*(t^2-u z))^2
def active (z d L x : ℝ) := W z d L (v z x)

theorem active_eq (z d L x : ℝ) :
    Price.difference z d L x = Price.atomic d L + active z d L x-w z x := by
  unfold Price.difference Price.value Price.side Side.T Side.ell active W χ
  simp only [↓reduceIte]
  ring

theorem rate_two (L : ℝ) :
    Two Price.rate L (-exp (-L)/800) (exp (-L)/800) := by
  refine ⟨fun t => -exp (-t)/800,.of_forall fun t => ?_,rfl,?_⟩
  · exact ((((hasDerivAt_id' t).neg.exp).const_add 1).div_const 800).congr_deriv (by simp only [Pi.neg_apply]; ring)
  exact ((((hasDerivAt_id' L).neg.exp).neg).div_const 800).congr_deriv (by simp only [Pi.neg_apply]; ring)

theorem χ_smooth (z d : ℝ) : Smooth (χ z d) := by
  simpa only [χ, sub_eq_add_neg] using!
    ((alpha_smooth d).add (smooth_const (-alpha z))).add (smooth_const (-(2*Price.eta d*u z)))

def X (z o x : ℝ) := v z (o*T x)

theorem X_diff (z o : ℝ) : Differentiable ℝ (X z o) := by
  have h : Differentiable ℝ T := fun x => (T_deriv x).differentiableAt
  unfold X v; fun_prop

theorem can (z d o : ℝ) : Can (fun x L => active z d L (o*T x)) := by
  let a := χ z d
  let b := End.Heat.beta d
  let t := X z o
  have ht : Differentiable ℝ t := X_diff z o
  have ha : Smooth a := χ_smooth z d
  have hb : Smooth b := beta_smooth d
  have hr : Smooth Price.rate := fun l => ⟨_,_,rate_two l⟩
  have h₀ := Can.fixed (a:=fun _ : ℝ => Price.eta d*u z^2) (by fun_prop)
  have h₁ := Can.tensor ha (b:=fun x => t x^2) (by fun_prop)
  have h₂ := Can.tensor hb (b:=fun x => t x^3-3*u z*t x) (by fun_prop)
  have h₃ := Can.tensor hr (b:=fun x => -2*t x^4) (by fun_prop)
  have h₄ := Can.tensor (ha.mul ha) (b:=fun x => -2.5*t x^2) (by fun_prop)
  have h₅ := Can.tensor (ha.mul hb) (b:=fun x => -7.5*t x*(t x^2-u z)) (by fun_prop)
  have h₆ := Can.tensor (hb.mul hb) (b:=fun x => -5.625*(t x^2-u z)^2) (by fun_prop)
  refine ((((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅).add h₆).eq ?_
  intro x L
  unfold a b t X active W;ring

structure Represents (F : Primitive) (z d o : ℝ) : Prop where
  regular : Complete F
  value : ∀ x L, F.S x L = active z d L (o*T x)

theorem construct (z d o : ℝ) : ∃ F, Represents F z d o := by
  obtain ⟨F,h,l⟩ := can z d o
  exact ⟨F,h,l⟩

#print axioms construct
end AppendixE.Odds.Arc
