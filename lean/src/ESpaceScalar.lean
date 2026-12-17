import ESpaceCorners
import ESpaceMass
import ESpaceU

/-! Incompatibility of the two translation bounds at a first violation. -/
noncomputable section
namespace AppendixE.Space
open Real Set
set_option maxHeartbeats 1800000

variable {d l u q : ℝ}

private theorem interpolation {p x y : ℝ} (h : x < y) (hx : x ≤ p) (hy : p ≤ y) :
    ∃ t ∈ Icc (0:ℝ) 1, p=mix t x y := by
  have hp := sub_pos.mpr h
  exact ⟨(p-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr hx) hp.le,
    (div_le_one hp).mpr (by linarith)⟩,by unfold mix; field_simp; ring⟩

private theorem low_spacing (ha : 4.90 ≤ d) (hb : d ≤ 5.80)
    (hl : 1.39 ≤ l) (hu : l ≤ 6) (h₁ : u ≤ 0.20) (h₂ : u ≤ 0.20*(l-1.39)) :
    Fits d l u := by
  obtain ⟨t,ht,hl'⟩ := interpolation (by norm_num : (1.39:ℝ)<6) hl hu
  have he : Fits 4.90 l u :=
    Fits.vertical ht (by norm_num) hl' (by unfold mix; linarith) fits₁ fits₂
  have hf : Fits 5.80 l u :=
    Fits.vertical ht (by norm_num) hl' (by unfold mix at hl' ⊢; linarith) fits₃ fits₄
  obtain ⟨s,hs,hd⟩ := interpolation (by norm_num : (4.90:ℝ)<5.80) ha hb
  exact Fits.horizontal hs (by norm_num) (by norm_num) hd
    (by unfold mix; exact le_of_eq (by ring)) he hf

private theorem high_spacing (ha : 5.80 ≤ d) (hb : d ≤ 6.40)
    (hl : ell d ≤ l) (hu : l ≤ 6) (h₂ : u ≤ 0.20*(l-ell d)) :
    Fits d l u := by
  obtain ⟨t,ht,hd⟩ := interpolation (by norm_num : (5.80:ℝ)<6.40) ha hb
  have he : ell d = mix t 1.39 2.755 := by
    unfold ell
    rw [max_eq_left (sub_nonneg.mpr ha),hd]
    unfold mix
    ring
  have hc : ell d < 6 := by rw [he,mix]; linarith only [ht.2]
  obtain ⟨s,hs,hl'⟩ := interpolation hc hl hu
  have hf : Fits d 6 (0.20*(6-ell d)) :=
    Fits.horizontal ht (by norm_num) (by norm_num) hd
      (by rw [he]; unfold mix; exact le_of_eq (by ring)) fits₄ fits₆
  exact Fits.vertical hs (by linarith) hl' (by
    unfold mix at hl' ⊢; linarith only [h₂,hl']) (edge_ell ht hd he) hf

theorem scalar (ha : 4.90 ≤ d) (hb : d ≤ 6.40) (hq : q ≤ 20.80)
    (hl : ell d+drift q ≤ l) (hu : l ≤ 6) : U q < F d l := by
  have hp : 0 ≤ drift q := by unfold drift; positivity
  have hm : drift q ≤ 1 := by
    unfold drift
    linarith only [show max (q-14.79) 0 ≤ 6.01 from max_le (by linarith) (by norm_num)]
  have hf : Fits d l (0.20*drift q) := by
    rcases le_total d 5.80 with hd|hd
    · rw [ell,max_eq_right (sub_nonpos.mpr hd)] at hl
      exact low_spacing ha hd (by linarith) hu (by linarith) (by linarith)
    exact high_spacing hd hb (by linarith) hu (by linarith)
  apply lt_of_lt_of_le _ (hf.bound (by linarith))
  have hh := add_one_le_exp (0.20*drift q)
  unfold U drift at *
  linarith only [hh,le_max_right (q-14.79) 0]

#print axioms scalar
end AppendixE.Space
