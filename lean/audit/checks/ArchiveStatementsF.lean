import VerifiedABCDEF

/-! Independent consumer of the F interface. Restate the principal displays
using the underlying densities, integrals, moments and scalar constants. -/
noncomputable section
namespace CheckF
open MeasureTheory Real AppendixA AppendixF
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private abbrev density (ρ : Measure ℝ) (y : ℝ) := ∫ s, phi (y-s) ∂ρ
private abbrev fitted (ρ : Measure ℝ) (y : ℝ) :=
  (∫ s, phi (y-s)*s ∂ρ)/density ρ y
private abbrev loss (ρ ν : Measure ℝ) :=
  ∫ s, (∫ y, (fitted ρ (s+y)-s)^2*phi y) ∂ν

example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (h₂ : Integrable (fun x => x^2) ν) :
    let u := fun y => density ν y/density μ y-1
    (∀ y, fitted ν y - fitted μ y = deriv (fun t => log (1+u t)) y) ∧
    loss μ ν - loss ν ν = ∫ y, density μ y * (deriv u y)^2 / (1+u y) :=
  ⟨fun y => (Mix.log_deriv hμ hν y).deriv.symm, Mix.refit hμ hν h₂⟩

example {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (σ : SignedMeasure ℝ) :
    let J := σ.toJordanDecomposition
    let U := fun y => (∫ s, (s-fitted μ y)*phi (y-s) ∂J.posPart) -
      ∫ s, (s-fitted μ y)*phi (y-s) ∂J.negPart
    (∀ y, U y = density μ y * deriv
      (fun t => (density J.posPart t-density J.negPart t)/density μ t) y) ∧
    (U = 0 ↔ ∃ c : ℝ, σ = c • μ.toSignedMeasure) :=
  ⟨Mix.signed_identity hμ σ, Mix.kernel_iff hμ σ⟩

section Mixture
variable {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ) (hm : ∀ i, 0 < m i)
include hm

example (P : ι → Polynomial ℝ) :
    let f := fun i y => (P i).eval y
    let p := fun y => ∑ i, m i * phi (y-s i)
    let T := fun (F : ι → ℝ → ℝ) (y : ℝ) => (∑ i, m i * phi (y-s i) * F i y)/p y
    let Var := fun (F : ι → ℝ → ℝ) (y : ℝ) => T (fun i x => F i x ^ 2) y - T F y ^ 2
    let g := T (fun i _ => s i)
    let C := fun i y => (y-s i)*f i y-deriv (f i) y
    let D := Finset.univ.sup' Finset.univ_nonempty s - Finset.univ.inf' Finset.univ_nonempty s
    let lhs := ∫ y, p y * deriv (T f) y ^ 2
    lhs = (∑ i, m i * ∫ y, phi (y-s i) * deriv (f i) y ^ 2) +
        ∫ y, p y * (deriv g y * T f y ^ 2 + Var f y - Var C y) ∧
    lhs ≤ ∑ i, m i * ((∫ y, phi (y-s i) * deriv (f i) y ^ 2) +
        max 1 (D^2/4) * ∫ y, phi (y-s i) * f i y ^ 2) :=
  ⟨Post.polynomial_identity m s hm P, (Post.polynomial_bound_unshifted m s hm P).2⟩

variable (W : ι → Measure ℝ) (hw : ∀ i, IsProbabilityMeasure (W i)) (b v : ℝ)
    (hb : ∀ i, ∀ᵐ w ∂W i, |w| ≤ b) (hc : ∀ i, (∫ w, w ∂W i) = 0)
include hw hb hc

example (hv : ∀ i, (∫ w, w^2 ∂W i) ≤ v) :
    let μ := ∑ i, ENNReal.ofReal (m i) • Measure.dirac (s i)
    let ν := ∑ i, ENNReal.ofReal (m i) • (W i).map (fun w => s i+w)
    let D := Finset.univ.sup' Finset.univ_nonempty s - Finset.univ.inf' Finset.univ_nonempty s
    (∀ y, exp (-v/2) ≤ density ν y / density μ y) ∧
      loss μ ν - loss ν ν ≤ exp (v/2) * (∑ i, m i * (∫ w, w^2 ∂W i)^2) *
        ∑' r : ℕ, ((↑(r+2) : ℝ) + max 1 (D^2/4)) * b^(2*r) / (r+2).factorial := by
  refine ⟨fun y => ?_,Spread.refit_bound m s hm hw hb hc hv⟩
  have h := Spread.u_lower m s hm hw hb hc hv y
  rw [Mix.u, add_sub_cancel] at h
  exact h
end Mixture

open AppendixE.Series AppendixE.Series.Thermal

example {d : ℝ} (hd : 0 < d) (L : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let x := d/2+L/d
    let tail := fun t => ∫ y in Set.Ioi t, phi y
    let b := fun j : ℕ => iteratedDeriv (2*j)
      (fun u => π/cos (π*u) - 1/(1/4-u^2)) 0 / ((2*j).factorial : ℝ)
    ∃ R : ℝ → ℝ,
      (∫ y, AppendixE.End.Heat.w d L y) =
        tail x + exp (-L)*tail (d-x) +
        phi x * (∑ j ∈ Finset.range n, b j * H (2*j) (L/d) / d^(2*j+1)) +
        exp (-(d^2)/8-L/2)*R L ∧
      ∀ k t, |iteratedDeriv k R t| ≤ 2*phi 0 * (∫ y : ℝ, phi y * |y|^(2*n+k)) /
        ((3/2:ℝ)^(2*n+1) * d^(2*n+k+1)) :=
  ⟨Even.error d n, Even.expansion hd L n, Even.error_bound hd hn⟩

example {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (ℓ L : ℝ)
    (hb : |d^2/D^2-1| < 1) (k : ℕ) :
    let G := fun t u => ∫ z, phi z * AppendixE.Space.K (t*z-u)
    let Gk := fun t u (r : ℕ) => (-1:ℝ)^r * iteratedDeriv r (G t) u
    let q := fun j => P ((ℓ-L)/D) (d^2/D^2-1) j * (D^(k+j+1)*Gk D ℓ (k+j))
    Summable (fun j => |q j|) ∧ D^(k+1)*Gk d L k = ∑' j, q j :=
  ⟨(Even.shift hD hd ℓ L hb k).summable.abs,(Even.shift hD hd ℓ L hb k).tsum_eq.symm⟩

example (a b : ℝ) (N k : ℕ) (hN : 1 ≤ N) :
    let u := fun j => |P a b j| * μ (j+k)
    let α := |a| * √((N:ℝ)+1+k)/(N+1:ℝ)
    let β := |b| * max 1 (((N:ℝ)+k)/(N+1:ℝ))
    α+β < 1 → (∑' i, u (i+(N+1))) ≤ ((α+β)*u N + β*u (N-1))/(1-α-β) :=
  fun h => ((scalar_tails a b N hN).2 k h).2

end CheckF
