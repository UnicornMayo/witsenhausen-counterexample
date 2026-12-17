import MBridgeBranchesPieces

/-! Count the risk centers and the discontinuities of any selection of
minimizing actions. No additional switch can occur at a branch center. -/
noncomputable section
namespace MainPaper.Branches
open MeasureTheory Set Function Filter Topology AppendixA AppendixB AppendixD
set_option maxHeartbeats 1800000
variable {S g : ℝ → ℝ} {l q m r d : ℝ} {n : ℕ}

theorem Switch.discontinuous (h : Switch S g q d) (hd : 0 ≤ d)
    (hg : Estimator g) (hs : ∀ x, Minimum g x (S x)) : ¬ ContinuousAt S q := by
  intro hc
  have he := (strict_best hg hs).monotone.continuousAt_iff_leftLim_eq_rightLim.mp hc
  have hh := hd.trans_lt h.1
  rwa [he,sub_self,lt_self_iff_false] at hh

theorem Piece.regular_center (h : Piece S g m l r)
    (hg : Estimator g) (hs : ∀ x, Minimum g x (S x)) :
    S m = m ∧ ContinuousAt S m ∧ ∃! v, Minimum g m v := by
  have h₁ : ∃! v, Minimum g m v :=
    ⟨m,h.accurate.minimum hg,fun _ hv => h.accurate.fixed hg hv⟩
  exact ⟨h.full.fixed,unique_continuous hg hs h₁,h₁⟩

theorem Chain.span (h : Chain S g l r n) : l < r := by
  induction h with
  | one h => exact h.span
  | cons h _ _ ih => exact h.span.trans ih

theorem Chain.centers (h : Chain S g l r n)
    (hg : Estimator g) (hs : ∀ x, Minimum g x (S x)) :
    ∃ C : Finset ℝ, C.card = n ∧ (∀ x, x ∈ C ↔ x ∈ Icc l r ∧ Center g x) ∧
      ∀ x ∈ C, S x = x ∧ ContinuousAt S x ∧ ∃! v, Minimum g x v := by
  classical
  induction h with
  | @one l r m h =>
    refine ⟨{m},Finset.card_singleton _,fun x => ?_,fun x hx => ?_⟩
    · rw [Finset.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨h.full.interval,h.center⟩,fun hh => h.lone x hh.1 hh.2⟩
    rw [Finset.mem_singleton.mp hx]
    exact h.regular_center hg hs
  | @cons l q r m N h hj t ih =>
    obtain ⟨C,hC,hx,hc⟩ := ih
    have hmq : m < q := h.full.interval.2.lt_of_ne (by
      rintro rfl
      exact hj.discontinuous (by norm_num) hg hs (h.regular_center hg hs).2.1)
    have hm : m ∉ C := fun hh => hmq.not_ge ((hx m).mp hh).1.1
    refine ⟨insert m C,by rw [Finset.card_insert_of_notMem hm,hC],fun x => ?_,fun x hx' => ?_⟩
    · rw [Finset.mem_insert,hx]
      constructor
      · rintro (rfl|⟨⟨h₁,h₂⟩,h₃⟩)
        · exact ⟨⟨h.full.interval.1,(hmq.trans t.span).le⟩,h.center⟩
        exact ⟨⟨h.span.le.trans h₁,h₂⟩,h₃⟩
      rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact (le_total x q).imp (fun h' => h.lone x ⟨h₁,h'⟩ h₃) (fun h' => ⟨⟨h',h₂⟩,h₃⟩)
    rcases Finset.mem_insert.mp hx' with rfl|h'
    · exact h.regular_center hg hs
    exact hc x h'

theorem Chain.jumps (h : Chain S g l r n)
    (hg : Estimator g) (hs : ∀ x, Minimum g x (S x)) :
    ∃ J : Finset ℝ, J.card + 1 = n ∧
      (∀ x, x ∈ J ↔ x ∈ Ioo l r ∧ ¬ ContinuousAt S x) ∧
      ∀ x ∈ J, Switch S g x 5.03 := by
  classical
  induction h with
  | one h =>
    refine ⟨∅,rfl,fun x => ?_,fun _ hx => (Finset.notMem_empty _ hx).elim⟩
    exact ⟨fun hx => (Finset.notMem_empty _ hx).elim,fun hh =>
      (hh.2 (unique_continuous hg hs (h.unique x hh.1))).elim⟩
  | @cons l q r m N h hj t ih =>
    obtain ⟨J,hJ,hx,hj'⟩ := ih
    have hq : q ∉ J := fun hh => (lt_irrefl q) ((hx q).mp hh).1.1
    refine ⟨insert q J,by rw [Finset.card_insert_of_notMem hq,hJ],fun x => ?_,fun x hx' => ?_⟩
    · rw [Finset.mem_insert,hx]
      constructor
      · rintro (rfl|⟨⟨h₁,h₂⟩,h₃⟩)
        · exact ⟨⟨h.span,t.span⟩, hj.discontinuous (by norm_num) hg hs⟩
        exact ⟨⟨h.span.trans h₁,h₂⟩,h₃⟩
      rintro ⟨⟨h₁,h₂⟩,h₃⟩
      rcases lt_trichotomy x q with hl|he|hr
      · exact (h₃ (unique_continuous hg hs (h.unique x ⟨h₁,hl⟩))).elim
      · exact .inl he
      exact .inr ⟨⟨hr,h₂⟩,h₃⟩
    rcases Finset.mem_insert.mp hx' with rfl|h'
    · exact hj
    exact hj' x h'

#print axioms Piece.regular_center
#print axioms Chain.centers
#print axioms Chain.jumps
end MainPaper.Branches
