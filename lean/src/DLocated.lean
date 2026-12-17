import DChain
import DMirrorGroup

/-! Local form of the four rows of the center-spacing theorem used by
Appendix D. We retain only the estimates actually needed in this appendix. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 1600000
variable {S g : ℝ → ℝ} {l m n L U x a b s t y z : ℝ}

structure Located (g : ℝ → ℝ) (m n : ℝ) : Prop where
  left : Accurate g m
  right : Accurate g n
  touch : m ≤ 7.50 ∧ -7.50 ≤ n
  span : 5.70 < n-m ∧ n-m < 7.70
  inner : m ≤ 6 → -6 ≤ n → 6.02 < n-m
  middle : m ≤ 4.75 → -4.75 ≤ n →
    6.03 < n-m ∧ risk g m ≤ 0.11 ∧ risk g n ≤ 0.11
  low_left : |m| ≤ 10.90 → risk g m ≤ 0.11
  low_right : |n| ≤ 10.90 → risk g n ≤ 0.11

theorem Located.mirror (h : Located g m n) : Located (reflect g) (-n) (-m) := by
  refine ⟨h.right.mirror,h.left.mirror,⟨by linarith [h.touch.2],by linarith [h.touch.1]⟩,
    by rw [neg_sub_neg]; exact h.span,?_,?_,?_,?_⟩
  · intro ha hb
    rw [neg_sub_neg]
    exact h.inner (by linarith) (by linarith)
  · intro ha hb
    rw [neg_sub_neg,reflect_risk,reflect_risk]
    obtain ⟨hc,hd,he⟩ := h.middle (by linarith) (by linarith)
    exact ⟨hc,he,hd⟩
  · rw [abs_neg,reflect_risk]; exact h.low_right
  rw [abs_neg,reflect_risk]; exact h.low_left

structure CentralTie (g : ℝ → ℝ) (m n U s t : ℝ) : Prop extends Tie g m n U s t where
  located : Located g m n

theorem Located.switch (h : Located g m n) (hg : Estimator g) :
    ∃ U s t, CentralTie g m n U s t := by
  have hp : Adjacent g m n := ⟨hg,h.left,h.right,by linarith [h.span.1],by linarith [h.span.2]⟩
  obtain ⟨U,s,t,ht⟩ := hp.tie
  exact ⟨U,s,t,ht,h⟩

namespace CentralTie
variable (h : CentralTie g m n U s t)
include h

theorem distances : (2.38 < U-m ∧ U-m < 4.19) ∧ (2.38 < n-U ∧ n-U < 4.19) := by
  have lo := h.located.span.1
  have hi := h.located.span.2
  have hl := Radii.central (sub_nonneg.mpr h.inside.1.le) (k:=n-U) (by
    have ht := (h.fit_left h.pair.left.low le_rfl).2
    unfold Radii.fits at ht ⊢; linarith) (by linarith) (by linarith)
  have hr := Radii.central (sub_nonneg.mpr h.inside.2.le) (k:=U-m) (by
    have ht := (h.fit_right h.pair.right.low le_rfl).2
    unfold Radii.fits at ht ⊢; linarith) (by linarith) (by linarith)
  exact ⟨⟨by linarith [hl.1],by linarith [hr.2]⟩,by linarith [hr.1],by linarith [hl.2]⟩

theorem jump_all : 5.03 < t-s := by
  apply h.toTie.jump h.located.span.1.le
  rcases le_total (-7.50) m with hm|hm
  · exact Or.inl (h.located.low_left (abs_le.mpr
      ⟨by linarith,by linarith [h.located.touch.1]⟩))
  exact Or.inr (h.located.low_right (abs_le.mpr ⟨by linarith [h.located.touch.2],
    by linarith [h.located.span.2]⟩))

theorem jump_flank (hl : m ≤ 4.75) (hr : -4.75 ≤ n) : 5.43 < t-s := by
  obtain ⟨hh,ha,hb⟩ := h.located.middle hl hr
  exact h.toTie.jump_middle hh ha hb

theorem radius_first (hm : |m| < 3.50) : 2.54 < U-m := by
  have hb := h.located.middle (by linarith [(abs_lt.mp hm).2])
    (by linarith [(abs_lt.mp hm).1,h.located.span.1])
  have hp := Radii.first (sub_nonneg.mpr h.inside.1.le) (k:=n-U) (by linarith [hb.1]) (by
    have ht := (h.fit_left h.pair.left.low le_rfl).2
    unfold Radii.fits at ht ⊢; linarith)
  linarith

theorem sharp (hx : x ∈ Icc m n) (ha : Minimum g x a) : risk g a < 0.27 :=
  h.pair.risk_sharp hx ha h.located.span.2.le

theorem incoming (hS : Response S g) (hn : 7.50 < n) : Incoming S g n U := by
  have hr := h.distances.2
  have he := h.right.value h.pair.est
  have hu : n < 15.20 := by linarith [h.located.touch.1,h.located.span.2]
  refine ⟨h.pair.right,⟨hn,by linarith⟩,⟨by linarith [hr.1],by linarith [hr.2]⟩,?_,?_,?_,?_⟩
  · rw [he]; exact h.right
  · exact fun x hx => h.after ⟨hx.1,hx.2.le⟩ (hS.best x)
  · intro x hx
    rw [he]
    linarith [action_order h.pair.est (hS.best x) h.left.best hx,h.jump_all]
  intro hh
  have hp := h.located.low_right (abs_le.mpr ⟨by linarith,hh⟩)
  have hl := h.located.inner (by linarith [h.located.span.1]) (by linarith)
  have hw := Radii.earlier (sub_nonneg.mpr h.inside.2.le) (k:=U-m) (by linarith)
    (by
      have ht := (h.fit_right hp (by norm_num)).2
      unfold Radii.fits at ht ⊢; linarith)
  exact ⟨by linarith,hp⟩
end CentralTie

theorem interior_segment (hS : Response S g) (hL : CentralTie g l m L a b)
    (hU : CentralTie g m n U s t) : Segment S g m L U ∧ Isolated S g m L U := by
  have hg := hS.fit.regular
  have hl := hL.distances.2
  have hr := hU.distances.1
  have hm (x : ℝ) (hx : x ∈ Ioo L U) : Short g m x (S x) := by
    rcases le_total x m with ha|ha
    · exact hL.after ⟨hx.1,ha⟩ (hS.best x)
    exact hU.before ⟨ha,hx.2⟩ (hS.best x)
  have ha := hL.right.value hg
  have hb := hU.left.value hg
  constructor
  · refine ⟨⟨hg,hU.pair.left,hL.inside.2,hU.inside.1,?_⟩,
      fun x hx => ((hm x hx).value hg).symm,⟨by linarith [hl.2],by linarith [hr.2]⟩,
      by linarith [hl.2,hr.2]⟩
    intro x hx
    rcases hx.1.eq_or_lt with rfl|h₁
    · rw [ha]; exact hL.right
    rcases hx.2.eq_or_lt with rfl|h₂
    · rw [hb]; exact hU.left
    rw [(hm x ⟨h₁,h₂⟩).value hg]
    exact hm x ⟨h₁,h₂⟩
  apply isolate
  · intro x hx
    rw [ha]
    linarith [hL.jump_all,action_order hg (hS.best x) hL.left.best hx]
  intro x hx
  rw [hb]
  linarith [hU.jump_all,action_order hg hU.right.best (hS.best x) hx]

structure Interior (S g : ℝ → ℝ) (m L U z : ℝ) : Prop extends Retained S g m L U z where
  range : |m| ≤ 7.50
  shift : |z-m| < 0.114
  positive : 0 ≤ m → z-m < 0.045*2.095

theorem interior_group (hS : Response S g) (hL : CentralTie g l m L a b)
    (hU : CentralTie g m n U s t) : Interior S g m L U (groupMean S L U) := by
  have hm : |m| ≤ 7.50 := abs_le.mpr ⟨hL.located.touch.2,hU.located.touch.1⟩
  obtain ⟨hs,hi⟩ := interior_segment hS hL hU
  obtain ⟨he,hf,hg⟩ := hs.inner hS hi hm (hU.located.low_left (by linarith))
    hL.distances.2 hU.distances.1
  exact ⟨he,hm,hf,hg⟩
#print axioms CentralTie.jump_all
#print axioms CentralTie.incoming
#print axioms interior_group
end AppendixD
