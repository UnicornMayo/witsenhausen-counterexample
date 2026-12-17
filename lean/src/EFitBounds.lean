import EFitRanges
import Mathlib.Topology.Order.Monotone

/-! The two simultaneous coefficient inequalities, with the least
nonnegative fourth-order allowance for the actual displaced risk. -/
noncomputable section
namespace AppendixE.Fit.Pair
open Real Set Scalar
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500

variable (P : Pair)
def approx (t : ℝ) := P.c₀+P.c₁*t+P.c₂*t^2+P.c₃*t^3
def feasible : Set ℝ := {r | 0 ≤ r ∧ ∀ t : ℝ, |t| ≤ 0.39 → P.approx t-r*t^4 ≤ P.excess t}
def beta4 := sInf P.feasible
def jointCap := (P.c₂-0.936*P.c₃+0.03)*(200/171)
def Conditions (b : ℝ) := (P.d ≤ 6.4 ∧ |P.L| ≤ 4.5 ∧ b = 0.008) ∨
  (6.4 ≤ P.d ∧ P.d ≤ 8.26 ∧ |P.L| ≤ 6.75 ∧ b = 0.00125)

theorem closed : IsClosed P.feasible := by
  have eq : P.feasible = Ici 0 ∩ ⋂ (t : ℝ) (_ : |t| ≤ 0.39),
      {r | P.approx t-r*t^4 ≤ P.excess t} := by
    ext z; simp [feasible]
  rw [eq]
  exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const)

variable {P} {b : ℝ}

theorem Conditions.checks (h : P.Conditions b) : P.Checks b := by
  rcases h with ⟨hd,he,rfl⟩|⟨hd,hu,he,rfl⟩
  · exact P.narrow hd he
  exact P.wide hd hu he

theorem Checks.positive (h : P.Checks b) : 0 ≤ P.c₃ := by
  simpa using P.lift 0 0 0 0 1 0 0 (by
    intro B h₁ h₂
    simpa [model] using (h B h₁ h₂).third)

theorem Checks.first (h : P.Checks b) : P.jointCap ∈ P.feasible := by
  have hz : P.Ω*P.C=0.03 := div_mul_cancel₀ _ P.Cpos.ne'
  constructor
  · have hh := P.lift P.Ω 0 0 1 (-0.936) 0 0 (by
      intro B h₁ h₂
      unfold model; linarith only [(h B h₁ h₂).zero])
    unfold jointCap; linarith only [hh,hz]
  intro t ht
  have hh := P.lift (P.Ω*t^4*(200/171)) (-1) (-t) (-t^2+t^4*(200/171))
      (-t^3-0.936*t^4*(200/171)) 1 t (by
    intro B h₁ h₂
    have he := (h B h₁ h₂).first t ht
    rw [show ∀ q : ℝ, q/0.855 = q*(200/171) by intro q;ring] at he
    unfold model
    linarith only [he])
  unfold approx jointCap
  linarith only [hh,congrArg (fun x => x*t^4) hz]

theorem Checks.second (h : P.Checks b) (hb : 0 ≤ b) : P.Γ b ∈ P.feasible := by
  have hz : P.allowance b*P.C=P.Γ b := div_mul_cancel₀ _ P.Cpos.ne'
  refine ⟨by unfold Γ; positivity,?_⟩
  intro t ht
  have hh := P.lift (P.allowance b*t^4) (-1) (-t) (-t^2) (-t^3) 1 t (by
    intro B h₁ h₂
    unfold model;linarith only [(h B h₁ h₂).second t ht])
  unfold approx
  linarith only [hh,congrArg (fun x => x*t^4) hz]

theorem uniform (h : P.Conditions b) :
    IsLeast P.feasible P.beta4 ∧ 0 ≤ P.c₃ ∧
    -0.03 ≤ P.c₂ - 0.936*|P.c₃| - 0.855*P.beta4 ∧ P.beta4 ≤ b*(1+exp (-P.L)) := by
  have hb : 0 ≤ b := by
    rcases h with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> norm_num
  have hc := h.checks
  have hl : IsLeast P.feasible P.beta4 := P.closed.isLeast_csInf ⟨_,hc.first⟩ ⟨0,fun _ hm => hm.1⟩
  refine ⟨hl,hc.positive,?_,hl.2 (hc.second hb)⟩
  rw [abs_of_nonneg hc.positive]
  have ht := hl.2 hc.first
  unfold jointCap at ht
  linarith only [ht]

theorem price_lower (h : P.Conditions b) {t : ℝ} (ht : |t| ≤ 0.39) :
    P.c₀+P.c₁*t+P.c₂*t^2+P.c₃*t^3-P.beta4*t^4 ≤ P.excess t := (uniform h).1.1.2 t ht

#print axioms uniform
#print axioms price_lower
end AppendixE.Fit.Pair
