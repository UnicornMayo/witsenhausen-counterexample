import CQuadrature
import CCredit

/-! Price a reduced overlap from a finite set of samples of any
nonnegative analytic minorant. It may be the reduced integrand itself. -/
noncomputable section
namespace GridTransfer
open Real Filter Topology MeasureTheory AppendixC.Source
variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable {p : Law Ω} {q : Law J} {η d ν : ℝ} {D : Ω → ℝ} {M : Ω → ℝ → ℝ}
variable (K L : Kernel p q η ν d D M)

theorem finite_credit (hη : 0 < η) (hν : 0 ≤ ν) (h : Draw p η d D)
    (hi : ∀ o, Integrable (reduced K L o)) (hf : Integrable (full K L))
    {f : Ω × J → ℝ → ℝ} {F : Ω × J → ℂ → ℂ} {step width B : Ω × J → ℝ}
    (ht : ∀ o, 0 < width o) (hs : ∀ o, 0 < step o)
    (hpos : ∀ o x, 0 ≤ f o x) (hint : ∀ o, Integrable (f o))
    (hl : ∀ o x, f o x ≤ reduced K L o x)
    (hre : ∀ o (x : ℝ), F o x = (f o x:ℂ))
    (ha : ∀ o (z : ℂ), |z.im| ≤ width o → AnalyticAt ℂ (F o) z)
    (hd : ∀ o, Tendsto (f o) (cocompact ℝ) (𝓝 0))
    (hb : ∀ o (z : ℂ), |z.im| ≤ width o → ‖F o z‖ ≤ B o*f o z.re)
    (samples : Ω × J → Finset ℤ) {price : Ω × J → ℝ}
    (hprice : ∀ o, price o ≤ step o/(1+2*B o/(exp (2*π*width o/step o)-1)) *
      ∑ j ∈ samples o, f o ((j:ℝ)*step o)) :
    (p.pair q).avg price ≤ ∫ y, full K L y := by
  apply credit K L hη hν h hi hf
  intro o
  exact (hprice o).trans ((relative_quadrature (ht o) (hs o) (hpos o) (hint o)
    (hre o) (ha o) (hd o) (hb o) (samples o)).trans (integral_mono (hint o) (hi o) (hl o)))
end GridTransfer
