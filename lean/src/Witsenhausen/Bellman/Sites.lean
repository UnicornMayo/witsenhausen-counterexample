import Witsenhausen.Bellman.Stage
import Witsenhausen.Bellman.Risk
import Witsenhausen.Bellman.Graph
import Witsenhausen.Bellman.Envelope

/-!
# Inputs to the continuous Bellman comparison

A graph uses only the candidate sites and the observation law. Feasibility
for a *single* estimator is required only of the selected list. In particular,
one must not restrict the infima to paths already known to be compatible.

The measure μ is the state law restricted to the test region, without
renormalization. Using almost-everywhere hypotheses permits arbitrary atoms
and the half-open partitions fix the treatment of boundary atoms.
-/

open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace Bellman

/-- The data fixed before testing a particular estimator. Observation weights
are masks ρ, distinct from the nonnegative multipliers w in (4.11). -/
structure Sites (V : Type*) (μ : Measure ℝ) where
  r : Rates
  law : ℝ → ℝ → ℝ
  z : V → ℝ
  R : V → ℝ
  h : V → ℝ → ℝ
  ρ : V → ℝ → ℝ
  ξ : V → ℝ
  w : V → ℝ
  link : V → V → Prop
  forward : ∀ u v, link u v → z u ≤ z v
  radius : ∀ u, 0 ≤ R u
  localCost : ∀ u, Integrable (h u) μ
  measurable : ∀ u, Measurable (ρ u)
  mask : ∀ u y, ρ u y ∈ Icc (0 : ℝ) 1
  allowance : ∀ u, 0 ≤ ξ u
  weight : ∀ u, 0 ≤ w u

namespace Sites
variable {V : Type*} {μ : Measure ℝ} (D : Sites V μ)

def ℓ (u : V) (y : ℝ) := D.ρ u y * D.law (D.z u) y
def e (g : ℝ → ℝ) (s : ℝ) := risk g (D.law s) s
def H (g : ℝ → ℝ) := stage D.r.a (D.e g)
def Estimates (g : ℝ → ℝ) := ∀ s, RiskOK g (D.law s) s
def Within (g : ℝ → ℝ) (u : V) := risk g (D.ℓ u) (D.z u) ≤ D.ξ u

/-- In the paper, the unweighted loss at action s uses unit-variance
Gaussian noise. Linear growth implies every integrability hypothesis. -/
theorem gaussian_estimates {g : ℝ → ℝ} (hg : LinearEstimator g)
    (hlaw : D.law = normalAt) : D.Estimates g := by
  intro s
  rw [hlaw]
  exact ⟨hg.measurable, measurable_gaussianPDFReal s 1, gaussianPDFReal_nonneg s 1,
    hg.gaussian_error s⟩

variable {D} {g : ℝ → ℝ}

theorem Estimates.masked (hg : D.Estimates g) (u : V) : RiskOK g (D.ℓ u) (D.z u) := by
  have hs := hg (D.z u)
  have hm : Measurable (D.ℓ u) := (D.measurable u).mul hs.density
  have hn : ∀ y, 0 ≤ D.ℓ u y := fun y =>
    mul_nonneg (D.mask u y).1 (hs.nonneg y)
  refine ⟨hs.estimator, hm, hn, hs.finite.mono' ?_ ?_⟩
  · exact (((hs.estimator.sub measurable_const).pow_const 2).mul hm).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn y))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hs.nonneg y) (D.mask u y).2) (sq_nonneg _)

theorem Estimates.nonneg (hg : D.Estimates g) (s : ℝ) : 0 ≤ D.e g s :=
  risk_nonneg (hg s)

theorem Estimates.integrable [IsFiniteMeasure μ] (hg : D.Estimates g)
    (hm : Integrable (fun x : ℝ => x^2) μ) : Integrable (D.H g) μ :=
  stage_integrable D.r.a_pos.le hg.nonneg hm

variable (D)

/-- A low-cost witness at x. The equality says the action attains the infimum. -/
def Minimizer (g : ℝ → ℝ) (x s : ℝ) : Prop :=
  D.H g x = D.r.a * (x-s)^2 + D.e g s ∧ D.r.c ≤ D.e g s

def Toward (g : ℝ → ℝ) (s : ℝ) (u : V) : Prop :=
  D.r.c + D.r.lam * (D.R u - |s-D.z u|) ≤ projectedRisk g (D.law s) s (D.z u)

def LeftTest (g : ℝ → ℝ) (v : V) : Prop :=
  ∀ᵐ x ∂μ, x < D.z v → D.H g x < D.r.cap → D.H g x < D.h v x →
    ∃ s, s ≤ D.z v ∧ D.Minimizer g x s ∧ D.Toward g s v

def RightTest (g : ℝ → ℝ) (u : V) : Prop :=
  ∀ᵐ x ∂μ, D.z u ≤ x → D.H g x < D.r.cap → D.H g x < D.h u x →
    ∃ s, D.z u ≤ s ∧ D.Minimizer g x s ∧ D.Toward g s u

def GapTest (g : ℝ → ℝ) (u v : V) : Prop :=
  ∀ᵐ x ∂μ, x ∈ Ico (D.z u) (D.z v) → D.H g x < D.r.cap →
    D.H g x < D.h u x → D.H g x < D.h v x →
    ∃ s, D.z u ≤ s ∧ s ≤ D.z v ∧ D.Minimizer g x s ∧ D.Toward g s u ∧ D.Toward g s v

def EmptyTest (g : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂μ, D.H g x < D.r.cap → ∃ s, D.Minimizer g x s

/-- Only the consecutive pairs in this list need the corresponding gap tests. -/
structure Selected (g : ℝ → ℝ) (u : V) (us : List V) : Prop where
  path : (u :: us).IsChain D.link
  accurate : ∀ v ∈ u :: us, D.Within g v
  first : D.LeftTest g u
  inner : (u :: us).IsChain (D.GapTest g)
  last : D.RightTest g (endSite u us)

/-- The two exterior costs and each gap cost integrate over disjoint
half-open pieces. In particular an atom at a site belongs on its right. -/
def left (v : V) := ∫ x in Iio (D.z v),
  leftBound D.r (D.z v) (D.R v) (D.h v x) x ∂μ

def right (u : V) := ∫ x in Ici (D.z u),
  rightBound D.r (D.z u) (D.R u) (D.h u x) x ∂μ

def gap (u v : V) := ∫ x in Ico (D.z u) (D.z v),
  gapBound D.r (D.z u) (D.z v) (D.R u) (D.R v) (D.h u x) (D.h v x) x ∂μ

def pair (u v : V) :=
  binaryPrice (D.ℓ u) (D.ℓ v) (D.z u) (D.z v) (D.w u) (D.w v)

def budget (u : V) := D.w u * D.ξ u

def graph : Graph V where
  link := D.link
  left := D.left
  right := D.right
  node := fun u => -D.budget u
  edge := fun u v => D.gap u v + D.pair u v

/-- Sum a function over consecutive pairs, without adding a closing edge. -/
def links (f : V → V → ℝ) (u : V) : List V → ℝ
  | [] => 0
  | v :: vs => f u v + links f v vs

def uncorrected (u : V) (us : List V) :=
  D.left u + links D.gap u us + D.right (endSite u us)

/-- The formula in (4.11). -/
def corrected (u : V) (us : List V) :=
  D.uncorrected u us - ((u :: us).map D.budget).sum + links D.pair u us

end Sites
end Bellman
