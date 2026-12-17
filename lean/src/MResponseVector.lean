import MResponseCross
import MStrictResult
import MResponseGramBase

/-! The simultaneous response of a finite list of switch ranks.
The scalar threshold law holds uniformly over minimizing selections.
Composing with the state rank converts the state derivative to the
matrix response in Corollary 3.4. -/
noncomputable section
namespace MainPaper.Response
open MeasureTheory Set Function Filter Topology Matrix
open MainPaper.Strict MainPaper.Carry MainPaper.Scalar
set_option maxHeartbeats 1800000

private theorem rescale (x y : ℝ) {a g l r : ℝ} (ha : 0 < a) (hg : 0 < g) (hlr : l < r) :
    g * ((-2*y - -2*x)/(2*a*(r-l))) = (x-y)/(a*g⁻¹*(r-l)) := by
  have h := sub_pos.mpr hlr
  field_simp
  ring

theorem switch_vector {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Measure ℝ} [IsProbabilityMeasure G] {γ : ℝ → ℝ}
    (q : Quantile G) (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x)))
    {T : ℝ → ℝ} {a : ℝ} (b : Regular q.Q T a) (u z : ι → ℝ)
    (hu : ∀ i, u i ∈ U) (hj : ∀ i, leftLim T (u i) < T (u i)) (e : ℝ → ℝ → ℝ)
    (hn : ∀ ε s, 0 ≤ e ε s) (hc' : ∀ ε, Continuous (e ε))
    (hd : ∀ s, Tendsto (fun p : ℝ × ℝ => (e p.1 p.2 - e 0 p.2)/p.1)
      ((𝓝[≠] 0) ×ˢ (𝓝 s))
      (𝓝 (-2 * inner ℝ (kernel (law_ne b.signal) s) (∑ j, z j • W b u j))))
    (hm : ∀ i s, Minimum a (e 0) (q.Q (u i)) s ↔ s = leftLim T (u i) ∨ s = T (u i)) :
    ∃ v : ℝ → ι → ℝ, v 0 = u ∧ HasDerivAt v (response b u *ᵥ z) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), (∃ S : ℝ → ℝ, ∀ x, Minimum a (e ε) x (S x)) ∧
        (∀ i, v ε i ∈ U) ∧
        (∀ S : ℝ → ℝ, (∀ x, Minimum a (e ε) x (S x)) → ∀ i y,
          (leftLim S y < (leftLim T (u i) + T (u i))/2 ∧
            (leftLim T (u i) + T (u i))/2 < rightLim S y) ↔ rank G y = v ε i) := by
  let Z := ∑ j, z j • W b u j
  let D := fun s => -2 * inner ℝ (kernel (law_ne b.signal) s) Z
  choose x hx hdx hcross using
    fun i => switch (D := D) b.pos (hj i) hn hc' hd (hm i)
  let v := fun ε i => rank G (x i ε)
  refine ⟨v, funext fun i => (congrArg (rank G) (hx i)).trans (q.right _ (hu i)), ?_, ?_⟩
  · apply hasDerivAt_pi.mpr
    intro i
    apply ((rank_deriv hc hp he (x i 0)).comp 0 (hdx i)).congr_deriv
    have hW : inner ℝ (W b u i) Z =
        inner ℝ (kernel (law_ne b.signal) (leftLim T (u i))) Z -
        inner ℝ (kernel (law_ne b.signal) (T (u i))) Z := inner_sub_left _ _ _
    rw [hx i, response_apply b u hu hj z i, d, (quantile_deriv q hc hp he (hu i)).deriv]
    rw [show (∑ j, z j • W b u j) = Z from rfl, hW]
    exact rescale _ _ b.pos (hp _) (hj i)
  · filter_upwards [eventually_all.mpr hcross] with ε hε
    refine ⟨best_exists b.pos (hn ε) (hc' ε), fun i => q.mem _, fun S hS i y => ?_⟩
    exact (hε i S hS y).trans q.rank_strict.injective.eq_iff.symm

#print axioms switch_vector
end MainPaper.Response
