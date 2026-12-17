import EOddsBuild

/-! Algebraic derivatives of the actual side charge. The derivative
pair is taken with respect to the log ratio, at fixed mass endpoints. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Rank End.Ref
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def pulse (a b u v : ℝ) := 2*a*v+3*b*(v^2-u)
def tangent (a b u v x y : ℝ) :=
  x*v^2+y*(v^3-3*u*v)-1.25*pulse a b u v*pulse x y u v
def jet₁ (z d L v : ℝ) :=
  tangent (χ z d L) (End.Heat.beta d L) (u z) v
    (deriv (End.Heat.alpha d) L) (deriv (End.Heat.beta d) L) + 0.0025*exp (-L)*v^4
def jet₂ (z d L v : ℝ) :=
  tangent (χ z d L) (End.Heat.beta d L) (u z) v
    (deriv (End.Heat.alpha d) L+deriv (deriv (End.Heat.alpha d)) L)
    (deriv (End.Heat.beta d) L+deriv (deriv (End.Heat.beta d)) L) -
  1.25*(pulse (deriv (End.Heat.alpha d) L) (deriv (End.Heat.beta d) L) (u z) v)^2

theorem Smooth.exact {f : ℝ → ℝ} (h : Smooth f) (L : ℝ) :
    Two f L (deriv f L) (deriv (deriv f) L) := by
  obtain ⟨_,_,hh⟩ := h L
  rw [hh.first.deriv,hh.second.deriv]
  exact hh

theorem Kconst (L x : ℝ) : Two (fun _ => x) L 0 0 :=
  ⟨fun _ => 0,.of_forall (fun _ => hasDerivAt_const _ _),rfl,hasDerivAt_const _ _⟩

theorem active_two (z d L t : ℝ) :
    Two (fun l => W z d l t) L (jet₁ z d L t) (jet₂ z d L t-jet₁ z d L t) := by
  have h₁ := (((alpha_smooth d).exact L).sub (Kconst L (alpha z))).sub
    (Kconst L (2*Price.eta d*u z))
  have h₂ := (beta_smooth d).exact L
  have h₃ := rate_two L
  have h₄ := (((Two.scale 2 h₁).mul (Kconst L t)).add
    ((Two.scale 3 h₂).mul (Kconst L (t^2-u z))))
  have h₀ := Kconst L (Price.eta d*u z^2)
  have h₅ := (h₀.add (h₁.mul (Kconst L (t^2)))).add (h₂.mul (Kconst L (t^3-3*u z*t)))
  have h₆ := h₅.sub ((Two.scale 2 h₃).mul (Kconst L (t^4)))
  simp only [W,show ∀ l, (2*χ z d l*t+3*End.Heat.beta d l*(t^2-u z))^2=
    (2*χ z d l*t+3*End.Heat.beta d l*(t^2-u z))*(2*χ z d l*t+3*End.Heat.beta d l*(t^2-u z)) by intro;ring]
  apply (h₆.sub (Two.scale 0.625 (h₄.mul h₄))).adjust
  all_goals simp only [jet₁,jet₂,tangent,pulse,χ] ; ring

def activeSlope (a b g u v : ℝ) :=
  2*a*(1-2.5*a)*v+b*(1-7.5*a)*(3*v^2-u)-2*b*u-8*g*v^3-22.5*b^2*v*(v^2-u)

theorem W_deriv (z d L t : ℝ) : HasDerivAt (W z d L)
    (activeSlope (χ z d L) (End.Heat.beta d L) (Price.rate L) (u z) t) t := by
  have ht := hasDerivAt_id' t
  have hc := ((ht.pow 2).const_mul (χ z d L)).const_add (Price.eta d*u z^2)
  have hb := ((ht.pow 3).sub (ht.const_mul (3*u z))).const_mul (End.Heat.beta d L)
  have hg := (ht.pow 4).const_mul (2*Price.rate L)
  have hr := (ht.const_mul (2*χ z d L)).add (((ht.pow 2).sub_const (u z)).const_mul
    (3*End.Heat.beta d L))
  refine (((hc.add hb).sub hg).sub ((hr.pow 2).const_mul 0.625)).congr_deriv ?_
  simp only [activeSlope,Pi.add_apply,Pi.pow_apply]
  ring

#print axioms active_two
#print axioms W_deriv
end AppendixE.Odds.Arc
