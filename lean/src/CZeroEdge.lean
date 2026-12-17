import CNode

/-! Zero overlap on an uncapped gap. The two site nodes are charged at
their vertices, so the exterior and interior sums have open endpoints. -/
noncomputable section
namespace GridTransfer.Exterior
open Finset
set_option maxHeartbeats 1700000

def side (C P c a d : ℝ) := min C (min P (c+a*(max d 0)^2))
def right (C P c a l u x : ℝ) := if l < x then side C P c a (u-x) else 0
def left (C P c a v r x : ℝ) := if x < r then side C P c a (x-v) else 0
def gap (C P Q c a l u v r x : ℝ) :=
  if l < x ∧ x < r then side C (min P Q) c a (max (u-x) (x-v)) else 0

variable {C P Q c a l u v r x d : ℝ}

lemma constant_side (hc : c ≤ C) (hp : c ≤ P) (hd : d ≤ 0) :
    side C P c a d = c := by
  simp only [side,max_eq_right hd,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    min_eq_right hp,min_eq_right hc]

lemma ignore_high (hh : C ≤ Q) :
    side C (min P Q) c a d = side C P c a d := by
  unfold side
  rw [← min_assoc,← min_assoc,min_eq_left ((min_le_left C P).trans hh),min_assoc]

theorem split_cost (hc : c ≤ C) (hl : l ≤ u) (hu : u ≤ v) (hr : v ≤ r) (hs : l < r)
    (hp : u ≤ x → c ≤ P) (hq : x ≤ v → c ≤ Q)
    (hp' : l < x → x < r → v ≤ x → C ≤ P)
    (hq' : l < x → x < r → x ≤ u → C ≤ Q) :
    gap C P Q c a l u v r x = right C P c a l u x + left C Q c a v r x - c := by
  unfold gap right left
  rcases le_or_gt x l with hx|hx
  · have hv := hx.trans (hl.trans hu)
    simp only [ite_eq_left (hx.trans_lt hs),hx.not_gt,false_and,
      ite_false,zero_add,constant_side hc (hq hv) (sub_nonpos.mpr hv),sub_self]
  rcases le_or_gt r x with hx'|hx'
  · have hw := hu.trans (hr.trans hx')
    simp only [ite_eq_left hx,hx'.not_gt,and_false,ite_false,add_zero,
      constant_side hc (hp hw) (sub_nonpos.mpr hw),sub_self]
  rw [ite_eq_left ⟨hx,hx'⟩,ite_eq_left hx,ite_eq_left hx']
  rcases le_or_gt x u with h|h
  · have hv := h.trans hu
    rw [max_eq_left (by linarith only [h,hv] : x-v ≤ u-x),ignore_high (hq' hx hx' h),
      constant_side hc (hq hv) (sub_nonpos.mpr hv),add_sub_cancel_right]
  rcases le_or_gt v x with h'|h'
  · rw [max_eq_right (by linarith only [h,h'] : u-x ≤ x-v),min_comm P Q,ignore_high (hp' hx hx' h'),
      constant_side hc (hp h.le) (sub_nonpos.mpr h.le),add_comm,add_sub_cancel_right]
  rw [constant_side hc (le_min (hp h.le) (hq h'.le))
      (max_le (sub_nonpos.mpr h.le) (sub_nonpos.mpr h'.le)),
    constant_side hc (hp h.le) (sub_nonpos.mpr h.le),
    constant_side hc (hq h'.le) (sub_nonpos.mpr h'.le),add_sub_cancel_right]

theorem zero_edge {N : Type*} [Fintype N] (mass X P Q : N → ℝ)
    (hc : c ≤ C) (hl : l ≤ u) (hu : u ≤ v) (hr : v ≤ r) (hs : l < r)
    (hp : ∀ i, u ≤ X i → c ≤ P i) (hq : ∀ i, X i ≤ v → c ≤ Q i)
    (hp' : ∀ i, l < X i → X i < r → v ≤ X i → C ≤ P i)
    (hq' : ∀ i, l < X i → X i < r → X i ≤ u → C ≤ Q i) (a : ℝ) :
    ∑ i, mass i * gap C (P i) (Q i) c a l u v r (X i) =
      (∑ i, mass i * right C (P i) c a l u (X i)) +
      (∑ i, mass i * left C (Q i) c a v r (X i)) - c * ∑ i, mass i := by
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [split_cost hc hl hu hr hs (hp i) (hq i) (hp' i) (hq' i)]
  ring
end GridTransfer.Exterior
