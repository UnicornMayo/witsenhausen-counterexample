import MBridgeBranchesSingle

/-! Complete analytic branches. Each interior branch joins two portions
at its risk center. Its analytic extension is the same function on both
sides, including at the two one-sided limits. -/
noncomputable section
namespace MainPaper.Branches
open MeasureTheory Set Function Filter Topology AppendixA AppendixB AppendixD
set_option maxHeartbeats 1800000

/-- The analytic function in Portion is certified on the closed interval,
with derivative strictly between 0 and 0.266 there. Assignment at either
end may use the adjacent branch. -/
structure Piece (S g : ℝ → ℝ) (m l r : ℝ) : Prop where
  span : l < r
  center : Center g m
  accurate : Accurate g m
  lone : ∀ x ∈ Icc l r, Center g x → x = m
  full : Portion S g m l r
  agrees : EqOn S (branch g m) (Ioo l r)
  unique : ∀ x ∈ Ioo l r, ∃! s, Minimum g x s

variable {g S : ℝ → ℝ} {l m n q p t : ℝ}

theorem Piece.endpoints (h : Piece S g m l n) :
    rightLim S l = branch g m l ∧ leftLim S n = branch g m n := by
  have hl := (h.full.analytic l (left_mem_Icc.mpr h.span.le)).continuousAt
  have hn := (h.full.analytic n (right_mem_Icc.mpr h.span.le)).continuousAt
  constructor
  · apply rightLim_eq_of_tendsto
    refine (hl.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.span] with x hx using (h.agrees hx).symm
  apply leftLim_eq_of_tendsto
  refine (hn.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h.span] with x hx using (h.agrees hx).symm

theorem Piece.smooth (h : Piece S g m l n) :
    S m = m ∧ StrictMonoOn (branch g m) (Icc l n) ∧
      AnalyticOnNhd ℝ (branch g m) (Icc l n) ∧
      ∀ x ∈ Icc l n, 0 < deriv (branch g m) x ∧ deriv (branch g m) x < 0.266 := by
  refine ⟨h.full.fixed,h.full.ordered,h.full.analytic,fun x hx => ?_⟩
  obtain ⟨hd,h₁,h₂⟩ := h.full.derivative x hx
  rw [hd.deriv]
  exact ⟨h₁,h₂⟩

/-- The switch is a genuine jump with no third minimizing action. -/
def Switch (S g : ℝ → ℝ) (q d : ℝ) : Prop :=
  d < rightLim S q - leftLim S q ∧
  ∀ v, Minimum g q v ↔ v = leftLim S q ∨ v = rightLim S q

private theorem interior (h : Junction S g m n q) : q ∈ Ioo m n := by
  obtain ⟨_,_,hh,_⟩ := h.limits
  exact hh.inside

theorem junction_switch (h : Junction S g m n q) : Switch S g q 5.03 := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄,_⟩ := h.limits
  rw [Switch, leftLim_eq_of_tendsto h₂, rightLim_eq_of_tendsto h₃]
  exact ⟨h₄,h₁⟩

theorem large_switch (h : LargeJump S g q) : Switch S g q 5.43 := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := h
  rw [Switch, leftLim_eq_of_tendsto h₂, rightLim_eq_of_tendsto h₃]
  exact ⟨h₄,h₁⟩

theorem left_piece (h : Junction S g m n q) : Piece S g m m q := by
  obtain ⟨hl,hr⟩ := interior h
  obtain ⟨_,_,hh,_⟩ := h.limits
  refine ⟨hl,h.adjacent.left,hh.pair.left,?_,h.left,fun _ hx => h.before ⟨hx.1.le,hx.2⟩,
    fun _ hx => h.only _ ⟨hx.1.le,(hx.2.trans hr).le⟩ hx.2.ne⟩
  intro x hx hc
  exact hx.1.eq_or_lt.elim Eq.symm (fun he =>
    (h.adjacent.empty x ⟨he,hx.2.trans_lt hr⟩ hc).elim)

theorem right_piece (h : Junction S g m n q) : Piece S g n q n := by
  obtain ⟨hl,hr⟩ := interior h
  obtain ⟨_,_,hh,_⟩ := h.limits
  refine ⟨hr,h.adjacent.right,hh.pair.right,?_,h.right,fun _ hx => h.after ⟨hx.1,hx.2.le⟩,
    fun _ hx => h.only _ ⟨(hl.trans hx.1).le,hx.2.le⟩ hx.1.ne'⟩
  intro x hx hc
  exact hx.2.eq_or_lt.elim id (fun he =>
    (h.adjacent.empty x ⟨hl.trans_le hx.1,he⟩ hc).elim)

theorem join_piece (h : Junction S g l m p) (k : Junction S g m n q) :
    Piece S g m p q := by
  have hl := (interior h).2
  have hr := (interior k).1
  have hp := right_piece h
  have hq := left_piece k
  have hh (x : ℝ) (hx : x ∈ Icc p q) :
      (x ∈ Icc p m) ∨ (x ∈ Icc m q) :=
    (le_total x m).imp (fun h' => ⟨hx.1,h'⟩) (fun h' => ⟨h',hx.2⟩)
  have act (x : ℝ) (hx : x ∈ Icc p q) :
      Short g m x (branch g m x) ∧ risk g (branch g m x) < 0.27 :=
    (hh x hx).elim (h.right.actions x) (k.left.actions x)
  refine ⟨hl.trans hr,h.adjacent.right,hp.accurate,fun x hx =>
    (hh x hx).elim (hp.lone x) (hq.lone x),
    ⟨h.right.fixed,⟨hl.le,hr.le⟩,?_,?_,?_,act⟩,?_,?_⟩
  · obtain ⟨_,_,ht,_⟩ := h.limits
    exact fun _ hx _ hy hxy =>
      action_order ht.pair.est (act _ hx).1.best (act _ hy).1.best hxy
  · exact fun x hx => (hh x hx).elim (h.right.analytic x) (k.left.analytic x)
  · exact fun x hx => (hh x hx).elim (h.right.derivative x) (k.left.derivative x)
  · intro x hx
    exact (le_total x m).elim (fun he => h.after ⟨hx.1,he⟩) (fun he => k.before ⟨he,hx.2⟩)
  intro x hx
  rcases le_total x m with he|he
  · exact h.only _ ⟨((interior h).1.trans hx.1).le,he⟩ hx.1.ne'
  exact k.only _ ⟨he,(hx.2.trans (interior k).2).le⟩ hx.2.ne

/-- A chain of exactly N analytic branches, alternating with N−1
switches. Every piece has positive length. -/
inductive Chain (S g : ℝ → ℝ) : ℝ → ℝ → ℕ → Prop where
  | one {l r m} : Piece S g m l r → Chain S g l r 1
  | cons {l q r m N} : Piece S g m l q → Switch S g q 5.03 →
      Chain S g q r N → Chain S g l r (N+1)

theorem chain {r L R U V : ℝ} {i j : ℕ} (h : CentralRun S g l m L U i)
    (k : CentralRun S g m r V R j) : Chain S g l r (i+j+1) ∧ Piece S g m U V := by
  cases h with
  | one h =>
    cases k with
    | one k =>
      exact ⟨.cons (left_piece h) (junction_switch h)
        (.cons (join_piece h k) (junction_switch k) (.one (right_piece k))), join_piece h k⟩
    | two k _ k' =>
      exact ⟨.cons (left_piece h) (junction_switch h)
        (.cons (join_piece h k) (junction_switch k)
          (.cons (join_piece k k') (junction_switch k') (.one (right_piece k')))), join_piece h k⟩
  | two h _ h' =>
    cases k with
    | one k =>
      exact ⟨.cons (left_piece h) (junction_switch h)
        (.cons (join_piece h h') (junction_switch h')
          (.cons (join_piece h' k) (junction_switch k) (.one (right_piece k)))), join_piece h' k⟩
    | two k _ k' =>
      exact ⟨.cons (left_piece h) (junction_switch h)
        (.cons (join_piece h h') (junction_switch h')
          (.cons (join_piece h' k) (junction_switch k)
            (.cons (join_piece k k') (junction_switch k') (.one (right_piece k'))))),
            join_piece h' k⟩

#print axioms Piece.smooth
#print axioms Piece.endpoints
#print axioms join_piece
#print axioms chain
end MainPaper.Branches
