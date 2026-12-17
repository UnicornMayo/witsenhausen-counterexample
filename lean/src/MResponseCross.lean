import MResponseCrossForce

/-! The local switch motion in Corollary 3.4. A single threshold works
for all minimizing selections. The variation hypothesis concerns the
risk only at perturbation parameter zero. -/
noncomputable section
namespace MainPaper.Response
open Set Filter Topology Function
set_option maxHeartbeats 1600000

variable {a x₀ l r v : ℝ} {e : ℝ → ℝ → ℝ} {D : ℝ → ℝ}

private theorem derivative_of_brackets {X : ℝ → ℝ} (hx : X 0 = x₀)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      x₀ + ε*v + |ε| * (-η) ≤ X ε ∧ X ε ≤ x₀ + ε*v + |ε| * η) :
    HasDerivAt X v 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [h (δ/2) (half_pos hδ), self_mem_nhdsWithin] with ε hε hn
  have hn' : ε ≠ 0 := hn
  have he : ε⁻¹ * (X ε - x₀) - v = (X ε - x₀ - ε*v) / ε := by
    rw [div_eq_inv_mul,mul_sub ε⁻¹ (X ε - x₀),inv_mul_cancel_left₀ hn']
  rw [Real.dist_eq, zero_add,smul_eq_mul,hx,he,abs_div,div_lt_iff₀ (abs_pos.mpr hn'),abs_lt]
  obtain ⟨hl,hr⟩ := hε
  constructor <;> linarith only [hl,hr,mul_pos hδ (abs_pos.mpr hn')]

theorem switch (ha : 0 < a) (hlr : l < r) (hn : ∀ ε s, 0 ≤ e ε s)
    (hc : ∀ ε, Continuous (e ε))
    (hd : ∀ s, Tendsto (fun p : ℝ × ℝ => (e p.1 p.2 - e 0 p.2)/p.1)
      ((𝓝[≠] 0) ×ˢ (𝓝 s)) (𝓝 (D s)))
    (hm : ∀ s, Minimum a (e 0) x₀ s ↔ s = l ∨ s = r) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧ HasDerivAt x ((D r-D l)/(2*a*(r-l))) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ S : ℝ → ℝ, (∀ y, Minimum a (e ε) y (S y)) →
      ∀ y, (leftLim S y < (l+r)/2 ∧ (l+r)/2 < rightLim S y) ↔ y = x ε := by
  let v := (D r-D l)/(2*a*(r-l))
  let m := (l+r)/2
  let X := fun ε => cut a (e ε) m
  have hv : 2*a*(r-l)*v = D r-D l :=
    mul_div_cancel₀ _ (mul_pos (mul_pos zero_lt_two ha) (sub_pos.mpr hlr)).ne'
  have hl : l < m := by unfold m; linarith
  have hr : m < r := by unfold m; linarith
  have hl₀ := (hm l).mpr (Or.inl rfl)
  have hr₀ := (hm r).mpr (Or.inr rfl)
  have h₁ : ∃ s, Minimum a (e 0) x₀ s ∧ s < m := ⟨l,hl₀,hl⟩
  have h₂ : ∃ s, Minimum a (e 0) x₀ s ∧ m < s := ⟨r,hr₀,hr⟩
  have hx : X 0 = x₀ := le_antisymm (cut_bounds ha h₁ h₂).2 (cut_bounds ha h₁ h₂).1
  have hb (η : ℝ) (hη : 0 < η) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∃ s, Minimum a (e ε) (x₀ + ε*v + |ε| * (-η)) s ∧ s < m) ∧
      (∃ s, Minimum a (e ε) (x₀ + ε*v + |ε| * η) s ∧ m < s) := by
    filter_upwards [force ha hlr hn (hc 0) hd hm hv (neg_ne_zero.mpr hη.ne'),
      force ha hlr hn (hc 0) hd hm hv hη.ne'] with ε hu hw
    constructor
    · obtain ⟨s,hs⟩ := exists_min ha (hn ε) (hc ε) (x₀ + ε*v + |ε| * (-η))
      exact ⟨s,hs,lt_of_not_ge fun h => (hu s hs).not_ge
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sub_nonneg.mpr h))⟩
    obtain ⟨s,hs⟩ := exists_min ha (hn ε) (hc ε) (x₀ + ε*v + |ε| * η)
    exact ⟨s,hs,lt_of_not_ge fun h => (hw s hs).not_ge
      (mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr h))⟩
  refine ⟨X,hx,derivative_of_brackets (v := v) hx
    (fun η hη => (hb η hη).mono fun _ h => cut_bounds ha h.1 h.2),?_⟩
  have hno : ∀ y, ¬ Minimum a (e 0) y m := by
    intro y hy
    rcases lt_trichotomy y x₀ with h|h|h
    · exact hl.not_ge (order ha hy hl₀ h)
    · subst y
      exact ((hm m).mp hy).elim hl.ne' hr.ne
    exact hr.not_ge (order ha hr₀ hy h)
  have he := (hb 1 zero_lt_one).and (midpoint_excluded ha hlr (hc 0) hd hm)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with ε h
  intro S hS
  by_cases hε : ε = 0
  · subst ε
    exact crossing ha (hc 0) h₁ h₂ hno hS
  obtain ⟨⟨hu,hw⟩,hx'⟩ := h hε
  exact crossing ha (hc ε) hu hw hx' hS

#print axioms switch
#print axioms best_exists
end MainPaper.Response
