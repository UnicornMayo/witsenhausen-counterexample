import DBranch
import DAnalytic

/-! Limits of the sender policy at a switch. No restriction is placed on
the choice of minimizing action at the switch itself. -/
noncomputable section
namespace AppendixD
open AppendixA Set Filter Topology
variable {g S : ℝ → ℝ} {m n q s t : ℝ}

theorem Short.limit_of_short (h : Short g m q s) (hg : Estimator g)
    {F : Filter ℝ} (hf : F ≤ 𝓝 q) (ha : ∀ᶠ x in F, Short g m x (S x)) :
    Tendsto S F (𝓝 s) := by
  have hb : Tendsto (branch g m) (𝓝 q) (𝓝 (branch g m q)) :=
    (h.smooth hg (analytic_of_estimator hg)).1.continuousAt
  rw [h.value hg] at hb
  exact (hb.mono_left hf).congr' (ha.mono fun _ hx => hx.value hg)

theorem Tie.limits (h : Tie g m n q s t) (hS : ∀ x, Minimum g x (S x)) :
    Tendsto S (𝓝[<] q) (𝓝 s) ∧ Tendsto S (𝓝[>] q) (𝓝 t) := by
  constructor
  · refine h.left.limit_of_short h.pair.est nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT h.inside.1] with x hx using
      h.before ⟨hx.1.le,hx.2⟩ (hS x)
  refine h.right.limit_of_short h.pair.est nhdsWithin_le_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT h.inside.2] with x hx using
    h.after ⟨hx.1,hx.2.le⟩ (hS x)

theorem Departure.limit_left (h : Departure g m q s t) (hS : ∀ x, Minimum g x (S x)) :
    Tendsto S (𝓝[<] q) (𝓝 s) := by
  refine h.old.limit_of_short h.est nhdsWithin_le_nhds ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [h.lower] : m < q)] with x hx using
    h.before ⟨hx.1.le,hx.2⟩ (hS x)

theorem Departure.right_lower (h : Departure g m q s t) (hS : ∀ x, Minimum g x (S x)) :
    ∀ᶠ x in 𝓝[>] q, t < S x := by
  filter_upwards [self_mem_nhdsWithin] with x hx using h.after hx (hS x)

#print axioms Tie.limits
#print axioms Departure.limit_left
#print axioms Departure.right_lower
end AppendixD
