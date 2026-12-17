import MContinueMain

/-! Exact accounting after Theorem 5.3. No fitted-receiver assumption
is needed for the extension whose cost is being bounded below. -/
noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD MainPaper.Scalar Set
set_option maxHeartbeats 2000000
variable {G ν : Measure ℝ} [IsFiniteMeasure G] {S g : ℝ → ℝ} {a p q : ℝ}
  (hS : Measurable S) (hg : Measurable g) (h₂ : Integrable (fun x => (S x)^2) G)
  (hc : Integrable (fun x => (S x-x)^2) G) (hj : Overlap.joint (G.map S) id g)

include hS hg h₂ hc hj

theorem increase (a : ℝ) (hp : (G.restrict (Iic q)).map S ≠ 0) :
    common a G S g - fittedCost a (G.restrict (Iic q)) S =
      common a (G.restrict (Ioi q)) S g + Rplus ((G.restrict (Iic q)).map S) g +
        Rminus ((G.restrict (Iic q)).map S) g := by
  rw [common_Iic a hS hc hj q, retained_common a hS h₂.restrict hp hg (joint_of_restrict hS hj _)]
  ring

theorem both_tails (a : ℝ) (hpq : p ≤ q) (hp : (G.restrict (Icc p q)).map S ≠ 0) :
    common a G S g - fittedCost a (G.restrict (Icc p q)) S =
      (common a (G.restrict (Iio p)) S g + Rminus ((G.restrict (Icc p q)).map S) g) +
      (common a (G.restrict (Ioi q)) S g + Rplus ((G.restrict (Icc p q)).map S) g) := by
  rw [common_Icc a hS hc hj hpq, retained_common a hS h₂.restrict hp hg (joint_of_restrict hS hj _)]
  ring

theorem excludes {P : ℝ → ℝ → EReal} (ha : 0 ≤ a)
    (h : Terminal ((G.restrict (Iic q)).map S) ν)
    (ho : ∀ s ∈ ν.support, ∀ t ∈ ((G.restrict (Ioi q)).map S).support, s ≤ t)
    (hl : ∀ᵐ x ∂G.restrict (Ioi q), P x (S x) ≤ (e g (S x) : EReal))
    {J' : ℝ} (hcand : ENNReal.ofReal (J' - fittedCost a (G.restrict (Iic q)) S) <
      stopping a ((G.restrict (Iic q)).map S) ν (G.restrict (Ioi q)) P) :
    J' < common a G S g := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ h.le
  have hb := hcand.trans_le (continuation ha hS hg h₂ hc hj h ho hl)
  have hu : common a (G.restrict (Ioi q)) S g + Rplus ((G.restrict (Iic q)).map S) g ≤
      common a G S g - fittedCost a (G.restrict (Iic q)) S := by
    rw [increase hS hg h₂ hc hj a h.full_pos]
    exact le_add_of_nonneg_right (integral_nonneg (minus_pos _ _))
  by_contra! hle
  exact hb.not_ge (ENNReal.ofReal_le_ofReal (hu.trans (sub_le_sub_right hle _)))

#print axioms increase
#print axioms both_tails
#print axioms excludes
end MainPaper.Continue
