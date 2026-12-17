import DTie
import DRadii

noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 1300000
variable {g : ℝ → ℝ} {m n q s t x u P : ℝ}

namespace Tie
variable (h : Tie g m n q s t)
include h

theorem radii : |q-m| = q-m ∧ |q-n| = n-q ∧ |s-m| = s-m ∧ |t-n| = n-t := by
  have hl := h.pair.left.lb h.pair.est h.left.best h.inside.1.le
  have hr := h.pair.right.ub h.pair.est h.right.best h.inside.2.le
  exact ⟨abs_of_pos (sub_pos.mpr h.inside.1),abs_sub_comm q n |>.trans
    (abs_of_pos (sub_pos.mpr h.inside.2)),abs_of_nonneg (sub_nonneg.mpr hl),
    abs_sub_comm t n |>.trans (abs_of_nonneg (sub_nonneg.mpr hr))⟩

theorem fit_left (hp : risk g m ≤ P) (hu : P ≤ 0.17) :
    n-q < 4.75 ∧ Radii.fits P (q-m) (n-q) := by
  obtain ⟨ha,hb,_⟩ := h.radii
  simpa only [ha,hb] using radius_fit h.pair.est h.pair.right hp hu
    h.right.best h.right.near.le (by linarith [h.pair.small])

theorem fit_right (hp : risk g n ≤ P) (hu : P ≤ 0.17) :
    q-m < 4.75 ∧ Radii.fits P (n-q) (q-m) := by
  obtain ⟨ha,hb,_⟩ := h.radii
  simpa only [ha,hb] using radius_fit h.pair.est h.pair.left hp hu
    h.left.best h.left.near.le (by linarith [h.pair.small])

theorem midpoint (hl : 5.70 ≤ n-m) (hu : n-m ≤ 7.70) :
    |q-(m+n)/2| < 0.45 ∧ q-m < 4.30 ∧ n-q < 4.30 := by
  have ha := midpoint_test (sub_nonneg.mpr h.inside.1.le)
    (h.fit_left h.pair.left.low le_rfl).2 (by linarith) (by linarith)
  have hb := midpoint_test (sub_nonneg.mpr h.inside.2.le)
    (h.fit_right h.pair.right.low le_rfl).2 (by linarith) (by linarith)
  rw [abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem jump (hl : 5.70 ≤ n-m) (hp : risk g m ≤ 0.11 ∨ risk g n ≤ 0.11) : 5.03 < t-s := by
  obtain ⟨ha,hb,hc,hd⟩ := h.radii
  rcases hp with hp|hp
  · have hj := (low_jump (sub_nonneg.mpr h.inside.1.le) (h.fit_left hp (by norm_num)).2
      (by linarith) (s:=s-m) (t:=n-t) (by linarith [h.left.strong hp]) (by linarith [h.right.shift])).2
    linarith
  have hj := (low_jump (sub_nonneg.mpr h.inside.2.le) (h.fit_right hp (by norm_num)).2
    (by linarith) (s:=n-t) (t:=s-m) (by linarith [h.right.strong hp]) (by linarith [h.left.shift])).2
  linarith

theorem jump_middle (hl : 6.03 < n-m) (hp : risk g m ≤ 0.11) (hq : risk g n ≤ 0.11) :
    5.43 < t-s := by
  obtain ⟨ha,hb,hc,hd⟩ := h.radii
  linarith [h.left.strong hp,h.right.strong hq]

theorem precise (hl : 5.70 ≤ n-m) (hu : n-m ≤ 7.70) (hx : x ∈ Icc m n) (hs : Minimum g x u) :
    risk g u < 0.27 ∧ ((Short g m x u ∧ (risk g m ≤ 0.11 → |u-m| < 0.43)) ∨
      (Short g n x u ∧ (risk g n ≤ 0.11 → |u-n| < 0.43))) := by
  obtain ⟨_,h₁,h₂⟩ := h.midpoint hl hu
  refine ⟨h.pair.risk_sharp hx hs hu,?_⟩
  rcases h.pair.cover hx hs with ha|ha
  · refine .inl ⟨ha, fun hp => ?_⟩
    have hb : x ≤ q := by
      by_contra! hq
      linarith [action_order h.pair.est h.right.best hs hq,
        (abs_lt.mp ha.near).2,(abs_lt.mp h.right.near).1,h.pair.gap]
    linarith [ha.strong hp,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  refine .inr ⟨ha, fun hp => ?_⟩
  have hb : q ≤ x := by
    by_contra! hq
    linarith [action_order h.pair.est hs h.left.best hq,
      (abs_lt.mp ha.near).1,(abs_lt.mp h.left.near).2,h.pair.gap]
  linarith [ha.strong hp,abs_sub_comm x n,abs_of_nonneg (sub_nonneg.mpr hx.2)]
end Tie

/-- The one-switch theorem includes isolated ties, without optimality of a
policy or assumptions on the initial state distribution. -/
theorem single_switch (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hn : AppendixA.slope g n = 0) (hp : risk g m ≤ 0.17) (hq : risk g n ≤ 0.17)
    (ho : m < n) (hd : n-m ≤ 8.06) :
    ∃ q s t, q ∈ Ioo m n ∧ s < t ∧
      (∀ u, Minimum g q u ↔ u = s ∨ u = t) ∧
      (∀ x ∈ Icc m n, x ≠ q → ∃! u, Minimum g x u) ∧
      (∀ x ∈ Icc m n, ∀ u, Minimum g x u →
        (|u-m| < 0.59 ∨ |u-n| < 0.59) ∧ risk g u < 0.31) ∧
      (5.70 ≤ n-m → n-m ≤ 7.70 → |q-(m+n)/2| < 0.45 ∧
        ∀ x ∈ Icc m n, ∀ u, Minimum g x u → risk g u < 0.27 ∧
         ((Short g m x u ∧ (risk g m ≤ 0.11 → |u-m| < 0.43)) ∨
          (Short g n x u ∧ (risk g n ≤ 0.11 → |u-n| < 0.43)))) := by
  have hh : Adjacent g m n := ⟨hg,⟨hm,hp⟩,⟨hn,hq⟩,ho,hd⟩
  obtain ⟨q,s,t,h⟩ := hh.tie
  refine ⟨q,s,t,h.inside,by linarith [h.gap],fun _ => h.exact_two,?_,?_,?_⟩
  · intro x hx hne
    obtain ⟨u,hu⟩ := minimum_exists hg x
    exact ⟨u,hu,fun _ hv => h.unique_off hx hne hv hu⟩
  · intro x hx u hu
    rcases hh.cover hx hu with hl|hr
    · exact ⟨.inl hl.near,by linarith [hl.low]⟩
    exact ⟨.inr hr.near,by linarith [hr.low]⟩
  intro hl hu
  exact ⟨(h.midpoint hl hu).1,fun _ hx _ hs => h.precise hl hu hx hs⟩
#print axioms single_switch
#print axioms Tie.jump
#print axioms Tie.jump_middle
end AppendixD
