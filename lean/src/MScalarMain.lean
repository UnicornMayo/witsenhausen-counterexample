import MScalarAbstract
import MScalarRealize
import MScalarRestrict
noncomputable section
namespace MainPaper.Scalar
open MeasureTheory Ordered Real
set_option maxHeartbeats 2000000

variable {n : ℕ} {a : ℝ} {G : Measure ℝ} [IsFiniteMeasure G]
    {Jstar : ℝ} {S : ℝ → ℝ}

theorem fitted_eq (θ : Layout n) (V : Shape n) (a : ℝ)
    (he : ∀ i, S =ᵐ[θ.state i] action θ V i) :
    fitted θ V a = fittedCost a (∑ i, ENNReal.ofReal (θ.m i) • θ.state i) S := by
  rw [fitted, ctrl_eq θ V a he, groups_map θ V he]
  rfl

theorem zero_allowance (θ : Layout n) (V : Shape n) (I : Set ℝ)
    (hsum : (∑ i, ENNReal.ofReal (θ.m i) • θ.state i) = G.restrict I)
    (he : ∀ i, S =ᵐ[θ.state i] action θ V i) (ha : 0 ≤ a)
    (hS : Measurable S) (hc : Integrable (fun x => (S x-x)^2) G)
    (hX : Integrable (fun x => x^2) G) (hmin : fittedCost a G S = Jstar) :
    fitted θ V a ≤ Jstar + 0 := by
  rw [fitted_eq θ V a he, hsum]
  exact minimizer_restrict ha hS hc hX hmin I

def change (θ₁ : Layout n) (V₀ V₁ : Shape n) : H n :=
  embed θ₁.m (fun i => V₁.f i - V₀.f i) (fun i => (V₁.sq i).sub (V₀.sq i))

theorem change_centered (V₀ V₁ : Shape n) (i : Fin n) :
    (∫ u, (V₁.f i - V₀.f i) u ∂ranks) = 0 := by
  simp only [Pi.sub_apply]
  rw [integral_sub ((V₁.sq i).integrable (by norm_num)) ((V₀.sq i).integrable (by norm_num)),
    V₁.zero,V₀.zero,sub_zero]

/-- The two changes, using only the masses of the second layout in the
inner product. The gradient conditions are exactly the four stated bounds. -/
def Estimates (p : Params) (a Jstar : ℝ) (θ₀ θ₁ : Layout n) (V₀ V₁ : Shape n) : Prop :=
  0 < n ∧ OrderedSupports (groups θ₁ V₁) n ∧
  fitted θ₁ V₁ a ≤ Jstar + p.d ∧ p.P - p.s ≤ proxy θ₀ V₀ a ∧
  ∃ (D e : ℝ) (G₀ G₁ : Fin n → ℝ → ℝ)
    (h₀ : ∀ i, MemLp (G₀ i) 2 ranks) (h₁ : ∀ i, MemLp (G₁ i) 2 ranks),
    0 ≤ D ∧ 0 ≤ e ∧
    p.κ * D - p.β * √D + e/2 ≤ proxy θ₁ V₀ a - proxy θ₀ V₀ a ∧
    inner ℝ (embed θ₁.m G₁ h₁) (change θ₁ V₀ V₁) + p.κsh * ‖change θ₁ V₀ V₁‖^2 ≤
      proxy θ₁ V₁ a - proxy θ₁ V₀ a ∧
    ‖embed θ₁.m G₀ h₀‖ ≤ p.ε ∧ ‖embed θ₁.m G₁ h₁ - embed θ₁.m G₀ h₀‖^2 ≤ p.Lsh * e

theorem bound_of_estimates {p : Params} (hp : p.Valid) {θ₀ θ₁ : Layout n} {V₀ V₁ : Shape n}
    (he : Estimates p a Jstar θ₀ θ₁ V₀ V₁) : p.bound ≤ Jstar := by
  obtain ⟨hn,ho,hfit,h0,_,_,_,_,_,_,hD,hE,hθ,hw,hg,hc⟩ := he
  have hv := compare hp hD hE _ _ _ h0 hθ hw hg hc
  exact le_of_add_le_add_right (hv.trans ((proxy_le θ₁ V₁ a hn ho).trans hfit))

abbrev Statistic := (k : ℕ) → Layout k → Shape k → ℝ

/-- Theorem 5.1. The number of groups, layouts and centered profiles
may all depend on the minimizer. The parameters depend only on b. -/
theorem scalar {Pol : Type*} {J : Pol → ℝ} (hmin : IsLeast (Set.range J) Jstar)
    {Θ : Set ℝ} {p : ℝ → Params} (hp : ∀ b ∈ Θ, (p b).Valid)
    (stat : Statistic) (a : ℝ)
    (h : ∀ x, J x = Jstar → ∃ b ∈ Θ, ∃ (k : ℕ) (θ₀ θ₁ : Layout k) (V₀ V₁ : Shape k),
      stat k θ₀ V₀ = b ∧ stat k θ₁ V₁ = b ∧ Estimates (p b) a (J x) θ₀ θ₁ V₀ V₁) :
    lower Θ p ≤ (Jstar : EReal) := by
  apply reduce hmin
  intro x hx
  obtain ⟨b,hb,_,_,_,_,_,_,_,he⟩ := h x hx
  exact ⟨b,hb,bound_of_estimates (hp b hb) he⟩

#print axioms compare
#print axioms zero_allowance
#print axioms scalar
end MainPaper.Scalar
