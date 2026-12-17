import VerifiedABCD

/-! Theorem 6.5. A stationary pair produces the same switch for every
pointwise best response, including either choice at the switch itself.
The estimator need only be measurable and of at most linear growth. -/
noncomputable section
namespace MainPaper.Branches
open MeasureTheory Set Function Filter Topology AppendixA AppendixB AppendixD
set_option maxHeartbeats 1800000
variable {g S : ℝ → ℝ} {m n q s t x v : ℝ}

theorem strict_best (hg : Estimator g) (hS : ∀ x, Minimum g x (S x)) : StrictMono S :=
  fun _ _ h => action_order hg (hS _) (hS _) h

theorem unique_continuous (hg : Estimator g) (hS : ∀ x, Minimum g x (S x))
    (hu : ∃! v, Minimum g x v) : ContinuousAt S x := by
  have hm := (strict_best hg hS).monotone
  apply hm.continuousAt_iff_leftLim_eq_rightLim.mpr
  exact hu.unique
    (best_limit hg (hm.tendsto_leftLim x) (Eventually.of_forall hS).frequently)
    (best_limit hg (hm.tendsto_rightLim x) (Eventually.of_forall hS).frequently)

private theorem near_center (hg : Estimator g) (hm : Accurate g m)
    (hv : |v-m| < 0.59) (hs : risk g m ≤ 0.11 → |v-m| < 0.43)
    (hz : Center g x) (hc : risk g x ≤ 0.11) (hx : |v-x| ≤ 0.59) : |v-x| < 0.43 := by
  have ha : Accurate g x := ⟨((center_iff_stationary hg).mp hz).2, by linarith⟩
  rcases lt_trichotomy m x with hl|he|hr
  · linarith [hm.gap ha hg hl, (abs_lt.mp hv).2, (abs_le.mp hx).1]
  · subst x; exact hs hc
  linarith [ha.gap hm hg hr, (abs_lt.mp hv).1, (abs_le.mp hx).2]

theorem switch_of_tie (h : Tie g m n q s t) (hS : ∀ x, Minimum g x (S x)) :
    leftLim S q = s ∧ rightLim S q = t ∧
      ∀ x ∈ Icc m n, ¬ ContinuousAt S x ↔ x = q := by
  obtain ⟨hl,hr⟩ := h.limits hS
  have he := leftLim_eq_of_tendsto hl
  have he' := rightLim_eq_of_tendsto hr
  refine ⟨he,he',fun x hx => ⟨fun hc => ?_, ?_⟩⟩
  · by_contra hne
    exact hc (unique_continuous h.pair.est hS ⟨S x,hS x,fun _ hu =>
      h.unique_off hx hne hu (hS x)⟩)
  rintro rfl hc
  have hm := (strict_best h.pair.est hS).monotone
  have hh := hm.continuousAt_iff_leftLim_eq_rightLim.mp hc
  rw [he,he'] at hh
  linarith [h.gap]

/-- Theorem 6.5, including the derivative formulation of stationarity
and the sharper displacement for every nearby low-risk center. -/
theorem single_switch (hg : Estimator g) (hm : deriv (risk g) m = 0)
    (hn : deriv (risk g) n = 0) (hp : risk g m ≤ 0.17) (hq : risk g n ≤ 0.17)
    (ho : m < n) (hd : n-m ≤ 8.06) :
    ∃ q s t, q ∈ Ioo m n ∧ s < t ∧
      (∀ v, Minimum g q v ↔ v = s ∨ v = t) ∧
      (∀ x ∈ Icc m n, x ≠ q → ∃! v, Minimum g x v) ∧
      (∀ S : ℝ → ℝ, (∀ x, Minimum g x (S x)) →
        leftLim S q = s ∧ rightLim S q = t ∧
        ∀ x ∈ Icc m n, ¬ ContinuousAt S x ↔ x = q) ∧
      (∀ x ∈ Icc m n, ∀ v, Minimum g x v →
        (|v-m| < 0.59 ∨ |v-n| < 0.59) ∧ risk g v < 0.31) ∧
      (5.70 ≤ n-m → n-m ≤ 7.70 → |q-(m+n)/2| < 0.45 ∧
        ∀ x ∈ Icc m n, ∀ v, Minimum g x v → risk g v < 0.27 ∧
          ∀ z, Center g z → risk g z ≤ 0.11 → |v-z| ≤ 0.59 → |v-z| < 0.43) := by
  rw [(hg.risk_diff m).deriv] at hm
  rw [(hg.risk_diff n).deriv] at hn
  have ha : Adjacent g m n := ⟨hg,⟨hm,hp⟩,⟨hn,hq⟩,ho,hd⟩
  obtain ⟨q,s,t,h⟩ := ha.tie
  refine ⟨q,s,t,h.inside,by linarith [h.gap],fun _ => h.exact_two,?_,
    fun _ hS => switch_of_tie h hS,?_,?_⟩
  · intro x hx hne
    obtain ⟨v,hv⟩ := minimum_exists hg x
    exact ⟨v,hv,fun _ hw => h.unique_off hx hne hw hv⟩
  · intro x hx v hv
    rcases ha.cover hx hv with h'|h'
    · exact ⟨.inl h'.near,by linarith [h'.low]⟩
    exact ⟨.inr h'.near,by linarith [h'.low]⟩
  intro hl hu
  refine ⟨(h.midpoint hl hu).1, fun _ hx _ hv => ?_⟩
  obtain ⟨h₁,h₂⟩ := h.precise hl hu hx hv
  refine ⟨h₁,fun _ hz hc hx' => ?_⟩
  rcases h₂ with ⟨hs,hs'⟩|⟨hs,hs'⟩
  · exact near_center hg ha.left hs.near hs' hz hc hx'
  exact near_center hg ha.right hs.near hs' hz hc hx'

#print axioms strict_best
#print axioms unique_continuous
#print axioms switch_of_tie
#print axioms single_switch
end MainPaper.Branches
