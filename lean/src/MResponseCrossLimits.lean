import MResponseCrossBase

/-! Consequences of the two-variable risk derivative. We use convergence
only as the perturbation tends to zero. -/
noncomputable section
namespace MainPaper.Response
open Set Filter Topology
set_option maxHeartbeats 1400000

abbrev Variation (e : ℝ → ℝ → ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ s, Tendsto (fun p : ℝ × ℝ => (e p.1 p.2 - e 0 p.2)/p.1)
    ((𝓝[≠] 0) ×ˢ (𝓝 s)) (𝓝 (D s))

variable {a x₀ l r s : ℝ} {e : ℝ → ℝ → ℝ} {D : ℝ → ℝ}

theorem risk_limit {ι : Type} {L : Filter ι} {ε V : ι → ℝ}
    (hc : Continuous (e 0)) (hd : Variation e D)
    (hε : Tendsto ε L (𝓝[≠] 0)) (hV : Tendsto V L (𝓝 s)) :
    Tendsto (fun i => e (ε i) (V i)) L (𝓝 (e 0 s)) := by
  have hd' : Tendsto (fun i => (e (ε i) (V i) - e 0 (V i)) / ε i) L (𝓝 (D s)) :=
    (hd s).comp (hε.prodMk hV)
  have h := (hd'.mul (tendsto_nhdsWithin_iff.mp hε).1).add ((hc.tendsto s).comp hV)
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hε).2] with i hi
  simp only [Function.comp_apply,div_mul_cancel₀ _ (show ε i ≠ 0 from hi),sub_add_cancel]

/-- Quadratic control cost confines minimizing actions to a common compact
interval along every convergent sequence of states and perturbations. -/
theorem compact_min {ε X V : ℕ → ℝ} (ha : 0 < a)
    (hn : ∀ ε s, 0 ≤ e ε s) (hc : Continuous (e 0)) (hd : Variation e D)
    (hε : Tendsto ε atTop (𝓝[≠] 0)) (hX : Tendsto X atTop (𝓝 x₀))
    (hm : ∀ i, Minimum a (e (ε i)) (X i) (V i)) :
    ∃ s : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (V ∘ φ) atTop (𝓝 s) := by
  have he := risk_limit hc hd hε (tendsto_const_nhds (x := (0 : ℝ)))
  have hb := hX.abs.add (((((tendsto_const_nhds (x := a)).mul
    (((tendsto_const_nhds (x := (0 : ℝ))).sub hX).pow 2)).add he).div_const a).add
      (tendsto_const_nhds (x := (1 : ℝ))))
  obtain ⟨M,hM⟩ := hb.bddAbove_range
  have hV (i : ℕ) : V i ∈ Icc (-M) M :=
    abs_le.mp ((sublevel ha (hn _) (hm i 0)).trans (hM (mem_range_self i)))
  obtain ⟨s,_,φ,hφ,hs⟩ := isCompact_Icc.tendsto_subseq hV
  exact ⟨s,φ,hφ,hs⟩

theorem moving_min {ε X V : ℕ → ℝ} (hc : Continuous (e 0)) (hd : Variation e D)
    (hε : Tendsto ε atTop (𝓝[≠] 0)) (hX : Tendsto X atTop (𝓝 x₀))
    (hV : Tendsto V atTop (𝓝 s)) (hm : ∀ i, Minimum a (e (ε i)) (X i) (V i)) :
    Minimum a (e 0) x₀ s := by
  intro t
  have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto
    ((ha.mul ((hV.sub hX).pow 2)).add (risk_limit hc hd hε hV))
    ((ha.mul ((ht.sub hX).pow 2)).add (risk_limit hc hd hε ht))
    (Eventually.of_forall fun i => hm i t)

theorem midpoint_excluded (ha : 0 < a) (hlr : l < r) (hc : Continuous (e 0))
    (hd : Variation e D) (hm : ∀ s, Minimum a (e 0) x₀ s ↔ s = l ∨ s = r) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x, ¬ Minimum a (e ε) x ((l+r)/2) := by
  let m := (l+r)/2
  have hl : l < m := by unfold m; linarith
  have hr : m < r := by unfold m; linarith
  have hx : ¬ Minimum a (e 0) x₀ m := by
    rw [hm]
    exact fun h => h.elim hl.ne' hr.ne
  have hstrict (w : ℝ) (hw : w = l ∨ w = r) :
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ), a*(w-x₀)^2 + e ε w < a*(m-x₀)^2 + e ε m := by
    have h₀ := (hm w).mpr hw
    have h₁ : a*(w-x₀)^2 + e 0 w < a*(m-x₀)^2 + e 0 m :=
      lt_of_not_ge fun h => hx (fun t => h.trans (h₀ t))
    have ht (s : ℝ) : Tendsto (fun ε => a*(s-x₀)^2 + e ε s)
        (𝓝[≠] (0 : ℝ)) (𝓝 (a*(s-x₀)^2 + e 0 s)) :=
      tendsto_const_nhds.add (risk_limit hc hd tendsto_id tendsto_const_nhds)
    exact (ht w).eventually_lt (ht m) h₁
  filter_upwards [hstrict l (Or.inl rfl),hstrict r (Or.inr rfl)] with ε h₁ h₂
  intro x h
  change Minimum a (e ε) x m at h
  rcases le_total x x₀ with hxx|hxx
  · linarith only [h₁,h l,mul_nonneg (mul_pos ha (sub_pos.mpr hl)).le (sub_nonneg.mpr hxx)]
  linarith only [h₂,h r,mul_nonneg (mul_pos ha (sub_pos.mpr hr)).le (sub_nonneg.mpr hxx)]

#print axioms compact_min
#print axioms moving_min
#print axioms midpoint_excluded
end MainPaper.Response
