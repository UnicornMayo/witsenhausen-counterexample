import ARisk
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Operations
noncomputable section
namespace MainPaper.Scalar
open Real
set_option maxHeartbeats 1500000

/-- Numerical data for one fixed value of the statistic. Positivity outside
the comparison set is immaterial. -/
structure Params where
  P : ℝ
  s : ℝ
  d : ℝ
  κ : ℝ
  β : ℝ
  κsh : ℝ
  Lsh : ℝ
  ε : ℝ

def Params.Valid (p : Params) : Prop :=
  0 < p.κ ∧ 0 ≤ p.β ∧ 0 ≤ p.Lsh ∧ 0 ≤ p.ε ∧ p.Lsh < 2*p.κsh

def Params.bound (p : Params) : ℝ :=
  p.P - p.s - p.d - p.β^2/(4*p.κ) - p.ε^2/(4*p.κsh - 2*p.Lsh)

theorem quadratic (a b x : ℝ) (ha : 0 < a) :
    -(b^2/(4*a)) ≤ a*x^2 - b*x := by
  rw [neg_le,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*a*x-b)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complete both squares before taking an infimum. -/
theorem compare {p : Params} (hp : p.Valid) {D e J00 J10 J11 : ℝ}
    (hD : 0 ≤ D) (he : 0 ≤ e) (G₀ G₁ w : E)
    (h0 : p.P - p.s ≤ J00)
    (hθ : p.κ * D - p.β * √D + e/2 ≤ J10 - J00)
    (hw : inner ℝ G₁ w + p.κsh * ‖w‖^2 ≤ J11 - J10)
    (hg : ‖G₀‖ ≤ p.ε) (hc : ‖G₁ - G₀‖^2 ≤ p.Lsh * e) :
    p.bound + p.d ≤ J11 := by
  obtain ⟨hk,_,hl,_,hsh⟩ := hp
  have h1 : -p.ε * ‖w‖ ≤ inner ℝ G₀ w := by
    have h := (abs_le.mp (abs_real_inner_le_norm G₀ w)).1
    linarith [mul_le_mul_of_nonneg_right hg (norm_nonneg w)]
  have h2 : -(e/2 + p.Lsh * ‖w‖^2/2) ≤ inner ℝ (G₁-G₀) w := by
    have h := (abs_le.mp (abs_real_inner_le_norm (G₁-G₀) w)).1
    have hle : ‖G₁-G₀‖ ≤ √p.Lsh * √e := by
      rw [← sqrt_mul hl]
      exact le_sqrt_of_sq_le hc
    have hy := sq_nonneg (√e - √p.Lsh * ‖w‖)
    have heq : (√e - √p.Lsh * ‖w‖)^2 =
        e + p.Lsh * ‖w‖^2 - 2 * (√p.Lsh * √e * ‖w‖) := by
      rw [sub_sq, mul_pow, sq_sqrt he, sq_sqrt hl]
      ring
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg w)]
  rw [inner_sub_left] at h2
  have q1 := quadratic p.κ p.β (√D) hk
  rw [sq_sqrt hD] at q1
  have q2 := quadratic (p.κsh-p.Lsh/2) p.ε ‖w‖ (by linarith)
  rw [show 4 * (p.κsh - p.Lsh/2) = 4*p.κsh - 2*p.Lsh by ring] at q2
  unfold Params.bound
  linarith

/-- The extended infimum also covers unbounded-below comparison families. -/
def lower (Θ : Set ℝ) (p : ℝ → Params) : EReal :=
  ⨅ b : Θ, ((p b).bound : EReal)

theorem reduce {Pol : Type*} {J : Pol → ℝ} {Jstar : ℝ} (hmin : IsLeast (Set.range J) Jstar)
    {Θ : Set ℝ} {p : ℝ → Params}
    (h : ∀ x, J x = Jstar → ∃ b ∈ Θ, (p b).bound ≤ J x) :
    lower Θ p ≤ (Jstar : EReal) := by
  obtain ⟨x,hx⟩ := hmin.1
  obtain ⟨b,hb,hle⟩ := h x hx
  exact iInf_le_of_le (⟨b,hb⟩ : Θ) (EReal.coe_le_coe_iff.mpr (hle.trans hx.le))
end MainPaper.Scalar
