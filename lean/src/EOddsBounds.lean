import EOddsTail
import EOddsConvex

noncomputable section
namespace AppendixE.Odds
open Real Set
set_option maxHeartbeats 1600000

structure Box (x w l u k j : ℝ) : Prop where
  len : 0 < w
  mass : I x w ∈ Icc l u
  lower : k ≤ slope x w
  upper : slope x w ≤ j

variable {x w l u a b c d j k m n : ℝ}

private theorem sandwich {p t v t' v' : ℝ} (hp : p ∈ Icc l u)
    (hl : v*l ≤ t) (hu : v*u ≤ t)
    (hl' : t' ≤ v'*l) (hu' : t' ≤ v'*u) :
    v*p ≤ t ∧ t' ≤ v'*p := by
  constructor
  · rcases _root_.le_total 0 v with h|h
    · exact (mul_le_mul_of_nonneg_left hp.2 h).trans hu
    exact (mul_le_mul_of_nonpos_left hp.1 h).trans hl
  rcases _root_.le_total 0 v' with h|h
  · exact hl'.trans (mul_le_mul_of_nonneg_left hp.1 h)
  exact hu'.trans (mul_le_mul_of_nonpos_left hp.2 h)

theorem certify (hw : 0 < w) (he : E x w ∈ Icc a b) (hi : I x w ∈ Icc l u)
    (h₁ : (k-x/25)*l ≤ a-1) (h₂ : (k-x/25)*u ≤ a-1)
    (h₃ : b-1 ≤ (j-x/25)*l) (h₄ : b-1 ≤ (j-x/25)*u) : Box x w l u k j := by
  obtain ⟨hl,hu⟩ := sandwich hi h₁ h₂ h₃ h₄
  refine ⟨hw,hi,?_,?_⟩
  · rw [slope,←sub_le_iff_le_add',le_div_iff₀ (I_pos hw x)]
    exact hl.trans (sub_le_sub_right he.1 _)
  rw [slope,←le_sub_iff_add_le',div_le_iff₀ (I_pos hw x)]
  exact (sub_le_sub_right he.2 _).trans hu

theorem forward (ht : T x ∈ Icc m n) (ht' : T (x+w) ∈ Icc c d)
    (he : E x w ∈ Icc a b) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hl : l ≤ m-b*d) (hu : n-a*c ≤ u) : I x w ∈ Icc l u := by
  rw [I_tail]
  exact ⟨hl.trans (sub_le_sub ht.1 (mul_le_mul he.2 ht'.2 (hc.trans ht'.1) (ha.trans (he.1.trans he.2)))),
    (sub_le_sub ht.2 (mul_le_mul he.1 ht'.1 hc (ha.trans he.1))).trans hu⟩

theorem reverse (ht : T x ∈ Icc m n) (ht' : T (x-w) ∈ Icc c d)
    (he : E (-x) w ∈ Icc a b) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hl : l ≤ a*c-n) (hu : b*d-m ≤ u) : I (-x) w ∈ Icc l u := by
  rw [I_back]
  exact ⟨hl.trans (sub_le_sub (mul_le_mul he.1 ht'.1 hc (ha.trans he.1)) ht.2),
    (sub_le_sub (mul_le_mul he.2 ht'.2 (hc.trans ht'.1) (ha.trans (he.1.trans he.2))) ht.1).trans hu⟩
end AppendixE.Odds
