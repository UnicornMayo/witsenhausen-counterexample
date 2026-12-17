import DOrder
import DShortLeft
import DClosed

/-! Stationary endpoints force one switch, including ties which a
choice of the minimizing sender policy might never use. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 1000000
variable {g : ℝ → ℝ} {m n s t x y u v q : ℝ}

structure Adjacent (g : ℝ → ℝ) (m n : ℝ) : Prop where
  est : Estimator g
  left : Accurate g m
  right : Accurate g n
  lt : m < n
  small : n-m ≤ 8.06

theorem Adjacent.gap (h : Adjacent g m n) : 3.6 < n-m :=
  h.left.gap h.right h.est h.lt

structure Short (g : ℝ → ℝ) (m x s : ℝ) : Prop where
  best : Minimum g x s
  near : |s-m| < 0.59
  low : risk g s < 0.30
  shift : |s-m| ≤ 0.133*|x-m|
  strong : risk g m ≤ 0.11 → |s-m| ≤ 0.098*|x-m|

theorem Short.unique (hs : Short g m x s) (ht : Short g m x t) (hg : Estimator g) :
    s = t := local_unique hg hs.best ht.best (by linarith [hs.low]) (by linarith [ht.low])
      (by linarith [abs_sub_le s m t,abs_sub_comm m t,hs.near,ht.near])

theorem Adjacent.cover (h : Adjacent g m n) (hx : x ∈ Icc m n) (hs : Minimum g x s) :
    Short g m x s ∨ Short g n x s := by
  have ha := h.left.lb h.est hs hx.1
  have hb := h.right.ub h.est hs hx.2
  rcases dichotomy h.est h.left.stat h.left.low hs ha (.inr ⟨n,h.gap,h.small,h.right.low⟩)
    with ⟨h₁,h₂,h₃,h₄⟩|hl
  · left
    refine ⟨hs,?_,h₂,?_,?_⟩ <;>
      simp only [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hx.1)] <;>
      assumption
  rcases dichotomy_left h.est h.right.stat h.right.low hs hb (.inr ⟨m,h.gap,h.small,h.left.low⟩)
    with ⟨h₁,h₂,h₃,h₄⟩|hr
  · right
    refine ⟨hs,?_,h₂,?_,?_⟩ <;>
      simp only [abs_sub_comm s n,abs_sub_comm x n,abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (sub_nonneg.mpr hx.2)] <;> assumption
  exact (no_third h.est h.left.low h.right.low hs h.small hl.le hr.le).elim

theorem Adjacent.risk_sharp (h : Adjacent g m n) (hx : x ∈ Icc m n) (hs : Minimum g x s)
    (hd : n-m ≤ 7.70) : risk g s < 0.27 := by
  rcases h.cover hx hs with hl|hr
  · exact short_sharp h.est h.left.stat h.left.low hs (h.left.lb h.est hs hx.1)
      (by linarith [(abs_lt.mp hl.near).2]) h.gap (by linarith) h.right.low
  exact short_sharp_left h.est h.right.stat h.right.low hs (h.right.ub h.est hs hx.2)
      (by linarith [(abs_lt.mp hr.near).1]) h.gap (by linarith) h.left.low

structure Tie (g : ℝ → ℝ) (m n q s t : ℝ) : Prop where
  pair : Adjacent g m n
  inside : q ∈ Ioo m n
  left : Short g m q s
  right : Short g n q t

theorem Adjacent.tie (h : Adjacent g m n) : ∃ q s t, Tie g m n q s t := by
  have hh (x : ℝ) (hx : x ∈ Icc m n) (s : ℝ) (hs : Minimum g x s) :
      s ∈ Icc m (m+0.59) ∨ s ∈ Icc (n-0.59) n := by
    rcases h.cover hx hs with hl|hr
    · exact .inl ⟨h.left.lb h.est hs hx.1,by linarith [(abs_lt.mp hl.near).2]⟩
    exact .inr ⟨by linarith [(abs_lt.mp hr.near).1],h.right.ub h.est hs hx.2⟩
  obtain ⟨q,hq,⟨s,⟨_,hs⟩,hm⟩,t,⟨ht,_⟩,hn⟩ := overlap h.est h.lt.le
    ⟨m,⟨le_rfl,by linarith⟩,h.left.minimum h.est⟩
    ⟨n,⟨by linarith,le_rfl⟩,h.right.minimum h.est⟩ hh
  have hgap := h.gap
  refine ⟨q,s,t,h,⟨hq.1.lt_of_ne ?_,hq.2.lt_of_ne ?_⟩,?_,?_⟩
  · rintro rfl
    linarith [h.left.fixed h.est hn]
  · rintro rfl
    linarith [h.right.fixed h.est hm]
  · exact (h.cover hq hm).resolve_right fun hr => by linarith [(abs_lt.mp hr.near).1]
  exact (h.cover hq hn).resolve_left fun hl => by linarith [(abs_lt.mp hl.near).2]

namespace Tie
variable (h : Tie g m n q s t)
include h

theorem gap : 2.42 < t-s := by
  linarith [h.pair.gap,(abs_lt.mp h.left.near).2,(abs_lt.mp h.right.near).1]

theorem exact_two : Minimum g q u ↔ u = s ∨ u = t := by
  constructor
  · intro hu
    exact (h.pair.cover (Ioo_subset_Icc_self h.inside) hu).imp
      (fun hl => hl.unique h.left h.pair.est) (fun hr => hr.unique h.right h.pair.est)
  rintro (rfl|rfl)
  · exact h.left.best
  exact h.right.best

theorem before (hx : x ∈ Ico m q) (hu : Minimum g x u) : Short g m x u := by
  have ha := action_order h.pair.est hu h.left.best hx.2
  apply (h.pair.cover ⟨hx.1,hx.2.le.trans h.inside.2.le⟩ hu).resolve_right
  intro hr
  linarith [h.pair.gap,(abs_lt.mp h.left.near).2,(abs_lt.mp hr.near).1]

theorem after (hx : x ∈ Ioc q n) (hu : Minimum g x u) : Short g n x u := by
  have ha := action_order h.pair.est h.right.best hu hx.1
  apply (h.pair.cover ⟨h.inside.1.le.trans hx.1.le,hx.2⟩ hu).resolve_left
  intro hl
  linarith [h.pair.gap,(abs_lt.mp h.right.near).1,(abs_lt.mp hl.near).2]

theorem unique_off (hx : x ∈ Icc m n) (hne : x ≠ q) (hu : Minimum g x u)
    (hv : Minimum g x v) : u = v := by
  rcases lt_or_gt_of_ne hne with hl|hr
  · exact (h.before ⟨hx.1,hl⟩ hu).unique (h.before ⟨hx.1,hl⟩ hv) h.pair.est
  exact (h.after ⟨hr,hx.2⟩ hu).unique (h.after ⟨hr,hx.2⟩ hv) h.pair.est

theorem unique (h' : Tie g m n x u v) : x = q ∧ u = s ∧ v = t := by
  have he : x = q := by
    by_contra hn
    linarith [h'.gap,h.unique_off (Ioo_subset_Icc_self h'.inside) hn h'.left.best h'.right.best]
  subst x
  exact ⟨rfl,h'.left.unique h.left h.pair.est,h'.right.unique h.right h.pair.est⟩
end Tie
#print axioms Adjacent.tie
#print axioms Tie.unique
end AppendixD
