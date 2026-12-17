import EOddsEngine
import Mathlib.Tactic.Ring

/-! Polynomial formulas used at one oriented group, after rescaling
the slope by 0.036. Moments A1 to A4 are for t=v/ω, with t defined
directly by the full slope 0.036. -/
noncomputable section
namespace AppendixE.Odds.Intv
open R
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
structure Terms where
  ω : ℝ
  χ : ℝ
  β : ℝ
  Γ : ℝ
  nominal : ℝ
  opposite : ℝ
  t : ℝ
  r : ℝ
  u₀ : ℝ
  e : ℝ
  g : ℝ
  f : ℝ
  h : ℝ
  K : ℝ
  G : ℝ
  A₁ : ℝ
  A₂ : ℝ
  A₃ : ℝ
  A₄ : ℝ
  V : ℝ

namespace Terms
variable (a : Terms)
def X := a.ω^2*(1-5*a.χ)
def Y := a.ω^3*(1-7.5*a.χ)
def W := a.ω^2*a.χ*(1-2.5*a.χ)
def u := a.ω^2*a.u₀
def v (t : ℝ) := a.ω*t
def slope (t : ℝ) :=
  let v := a.v t
  2*a.χ*(1-2.5*a.χ)*v + a.β*(1-7.5*a.χ)*(3*v^2-a.u) -
    2*a.β*a.u - 8*a.Γ*v^3 - 22.5*a.β^2*v*(v^2-a.u)
def reference (t B : ℝ) :=
  let w := -1.64*a.u
  let v := a.v t
  (2*w*v+3*B*(v^2-a.u))*(1-4*w-12*B*v)
def outerD := 0.065-0.036*a.ω*(a.slope a.t-a.reference a.t a.nominal)
def middleD := 0.036*a.ω*(a.slope a.r+a.reference a.r (-a.opposite))

def T (r s : ℝ) := a.Y*s - 7.5*(a.ω^3*a.β)*r
def Q₂ := a.A₄-2*a.u₀*a.A₂ + a.u₀^2
def mean (r s : ℝ) :=
  a.X*r*a.A₂+a.T r s*a.A₃ - (a.T r s+2*(a.ω^3*s))*a.u₀*a.A₁ -
    11.25*(a.ω^4*a.β)*s*a.Q₂
def pointH (r s t : ℝ) :=
  let v := a.v t
  let q := v^2-a.u
  (1-5*a.χ)*r*v^2 + ((1-7.5*a.χ)*s-7.5*a.β*r)*v*q -
    2*s*a.u*v-11.25*a.β*s*q^2

def own (t : ℝ) :=
  a.pointH a.e a.g t - a.mean (a.e-0.5*a.f) (a.g-0.5*a.h) +
    a.V + a.G*(a.ω^4*a.A₄-(a.v t)^4)
def other := 0.5*a.mean a.f a.h + a.V
def disp (b : Terms) (σ t : ℝ) := 0.225*σ+0.8*(σ+a.own t+b.other)

theorem point_eq (r s t : ℝ) : a.pointH r s t =
    a.X*r*t^2 + a.T r s*t*(t^2-a.u₀) -
    2*(a.ω^3*s)*a.u₀*t-11.25*(a.ω^4*a.β)*s*(t^2-a.u₀)^2 := by
  unfold pointH T X Y v u
  ring

theorem slope_eq (t : ℝ) : a.ω*a.slope t =
    2*a.W*t + a.β*a.Y*(3*t^2-a.u₀) - 2*(a.ω^3*a.β)*a.u₀ -
    8*(a.ω^4*a.Γ)*(t^2*t) - 22.5*(a.ω^4*a.β^2)*t*(t^2-a.u₀) := by
  unfold slope W Y v u
  ring

theorem mean_linear : a.mean (a.e-0.5*a.f) (a.g-0.5*a.h) =
    a.mean a.e a.g-0.5*a.mean a.f a.h := by unfold mean T;ring
end Terms

structure Fits (b : Params) (a : Terms) : Prop where
  omega : 0 ≤ a.ω ∧ a.ω ≤ 1
  lo : Hit b.outer a.t
  hi : Hit b.shared a.r
  lo₀ : Hit b.outer 0
  hi₀ : Hit b.shared 0
  g₀ : Hit b.J 0
  base : Hit U a.u₀
  beta : Hit b.B a.β
  quartic : Hit b.Γ₀ a.Γ
  nom₁ : Hit nom a.nominal
  nom₂ : Hit nom a.opposite
  χ₂ : Hit b.X a.X
  χ₃ : Hit b.Y a.Y
  χ₀ : Hit b.W a.W
  first : Hit b.E a.e
  second : Hit b.J a.g
  third : Hit b.F a.f
  fourth : Hit b.H a.h
  G : Hit b.G₀ a.G
  m₁ : Hit N₁ a.A₁
  m₂ : Hit N₂ a.A₂
  m₃ : ∃ z, Hit b.I z ∧ a.A₃=z*a.A₂
  m₄ : Hit b.T₄ a.A₄
  q₂ : Hit b.Q₂ a.Q₂
  v : Hit b.V a.V

variable {b : Params} {a : Terms} {x y : ℝ} {j : R}

theorem Hit.damp (h : Hit j x) (h₀ : Hit j 0) (hy : 0 ≤ y ∧ y ≤ 1) : Hit j (y*x) := by
  rcases le_total (0:ℝ) x with hx|hx
  · exact ⟨h₀.1.trans (mul_nonneg hy.1 hx),(mul_le_of_le_one_left hx hy.2).trans h.2⟩
  exact ⟨h.1.trans (by simpa using mul_le_mul_of_nonpos_right hy.2 hx),
    (mul_nonpos_of_nonneg_of_nonpos hy.1 hx).trans h₀.2⟩

theorem Hit.dampPow (h : Hit j x) (h₀ : Hit j 0) (hy : 0 ≤ y ∧ y ≤ 1) (n : ℕ) :
    Hit j (y^n*x) := h.damp h₀ ⟨pow_nonneg hy.1 n,pow_le_one₀ hy.1 hy.2⟩
theorem Hit.zeroLo (h : Hit j x) (hj : j.lo = 0) : Hit j 0 := by
  have he : val j.lo = 0 := by rw [hj]; simp [val]
  exact ⟨he.le,he.ge.trans (h.1.trans h.2)⟩
theorem Hit.zeroSq (h : Hit j x) : Hit j.square 0 := h.sq.zeroLo rfl

theorem Fits.u (h : Fits b a) : Hit U a.u := h.base.dampPow (h.base.zeroLo rfl) h.omega 2
theorem Fits.v₀ (h : Fits b a) (ht : Hit j x) (hz : Hit j 0) : Hit j (a.v x) :=
  ht.damp hz h.omega

macro "odds_constant" : tactic => `(tactic|norm_num [Hit,R.bin,R.c,R.point,val,D,k,nom,U,N₁,N₂,unitR])

theorem twice : Hit (c 2000000) 2 := by odds_constant
theorem thrice : Hit (c 3000000) 3 := by odds_constant
theorem half : Hit (c 500000) 0.5 := by odds_constant
theorem slopeRate : Hit (c 36000) 0.036 := by odds_constant

theorem Fits.slope (h : Fits b a) (ht : Hit j x) :
    Hit (b.slope j) (a.ω*a.slope x) := by
  rw [Terms.slope_eq]
  have hu := h.beta.dampPow (h.beta.zeroLo rfl) h.omega 3
  have hv := h.quartic.dampPow (h.quartic.zeroLo rfl) h.omega 4
  have hw := h.beta.sq.dampPow h.beta.zeroSq h.omega 4
  exact (((((twice.mul h.χ₀).mul ht).add ((h.beta.mul h.χ₃).mul
    ((thrice.mul ht.sq).sub h.base))).sub ((twice.mul hu).mul h.base)).sub
    (((show Hit (c 8000000) 8 by odds_constant).mul hv).mul (ht.sq.mul ht))).sub
    ((((show Hit (c 22500000) 22.5 by odds_constant).mul hw).mul ht).mul (ht.sq.sub h.base))

theorem Fits.nominal (h : Fits b a) {r : R} (ht : Hit j x) (hz : Hit j 0)
    (hb : Hit r y) : Hit (Params.nominal j r) (a.reference x y) := by
  have hv := h.v₀ ht hz
  have hw := (show Hit (c (-1640000)) (-1.64) by odds_constant).mul h.u
  exact (((twice.mul hw).mul hv).add ((thrice.mul hb).mul (hv.sq.sub h.u))).mul
    (((show Hit (c 1000000) 1 by odds_constant).sub ((show Hit (c 4000000) 4 by odds_constant).mul hw)).sub
      (((show Hit (c 12000000) 12 by odds_constant).mul hb).mul hv))

#print axioms Fits.slope
end AppendixE.Odds.Intv
