import ESpaceObservation
import AFinishExp

/-! Convex sublevel formulation of the F bound. After moving the
negative term across and dividing through, both exponential terms
are convex along admissible chords. -/
noncomputable section
namespace AppendixE.Space
open Real Set AppendixA AppendixA.Finish
set_option maxHeartbeats 2400000

def mix (t a b : ℝ) := (1-t)*a+t*b
def A₁ (d l : ℝ) := 0.011/2+l^2/(2*d^2)
def A₂ (d l u : ℝ) := A₁ d l + d^2/8-l/2+u
def scale (d u : ℝ) := exp u / (d-0.19)^2
def Fits (d l u : ℝ) :=
  1.09*π * scale d (A₁ d l) + 0.0928*√(2*π)*scale d (A₂ d l u) ≤ factor d

variable {d x y l p q s t u a b v i j : ℝ}

private theorem expOver (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hd : d=mix t x y) (hu : u ≤ mix t a b) :
    exp u/d^2 ≤ mix t (exp a/x^2) (exp b/y^2) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hy)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at hc
  have hp : 0 < d := by
    rw [hd,mix]
    rcases ht.1.eq_or_lt with he|he
    · simpa only [←he,sub_zero,one_mul,zero_mul,add_zero] using hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos he hy)
  have he (x a : ℝ) (h : 0 < x) : exp a/x^2 = exp (a-2*log x) := by
    rw [exp_sub,two_mul,exp_add,exp_log h,sq]
  rw [he _ _ hx,he _ _ hy,he _ _ hp,mix]
  apply le_trans _ (chord ht.1 ht.2 le_rfl le_rfl)
  apply exp_le_exp.mpr
  unfold mix at hu hd
  rw [←hd] at hc
  linarith only [hu,hc]

theorem invSq_mix (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hd : d=mix t x y) :
    1/d^2 ≤ mix t (1/x^2) (1/y^2) := by
  simpa only [exp_zero] using expOver ht hx hy hd
    (show (0:ℝ) ≤ mix t 0 0 by simp [mix])

private theorem factor_mix (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hd : d=mix t x y) :
    mix t (factor x) (factor y) ≤ factor d := by
  have hh := mul_le_mul_of_nonneg_left (invSq_mix ht hx hy hd)
    (by linarith [pi_lt_d4] : 0 ≤ 4-π)
  unfold mix at *
  unfold factor
  simp only [div_eq_mul_inv,mul_inv_rev] at hh ⊢
  linarith only [hh]

theorem square_mix (ht : t ∈ Icc (0:ℝ) 1) (hd : d=mix t x y) :
    d^2 ≤ mix t (x^2) (y^2) := by
  rw [hd]
  unfold mix
  linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x-y))]

private theorem scale_mix (ht : t ∈ Icc (0:ℝ) 1) (hx : 0.19 < x) (hy : 0.19 < y)
    (hd : d=mix t x y) (hu : u ≤ mix t a b) :
    scale d u ≤ mix t (scale x a) (scale y b) :=
  expOver ht (sub_pos.mpr hx) (sub_pos.mpr hy)
    (by rw [hd]; unfold mix; ring) hu

theorem Fits.mix_bound (ht : t ∈ Icc (0:ℝ) 1) (hx : 0.19 < x) (hy : 0.19 < y)
    (hd : d=mix t x y) (hl : l=mix t p q) (hu : u ≤ mix t a b)
    (hA : A₁ d l ≤ mix t (A₁ x p) (A₁ y q))
    (ha : Fits x p a) (hb : Fits y q b) :
    Fits d l u := by
  have hB : A₂ d l u ≤ mix t (A₂ x p a) (A₂ y q b) := by
    have hh := square_mix ht hd
    unfold mix at hu hA hh hl
    unfold mix A₂
    linarith only [hu,hA,hl,hh]
  have hi := mul_le_mul_of_nonneg_left (scale_mix ht hx hy hd hA)
    (show 0 ≤ 1.09*π by positivity)
  have hj := mul_le_mul_of_nonneg_left (scale_mix ht hx hy hd hB)
    (show 0 ≤ 0.0928*√(2*π) by positivity)
  unfold Fits at *
  apply le_trans _ (factor_mix ht (by linarith) (by linarith) hd)
  unfold mix at hi hj ⊢
  linarith only [hi,hj,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb ht.1]

theorem Fits.horizontal (ht : t ∈ Icc (0:ℝ) 1) (hx : 0.19 < x) (hy : 0.19 < y)
    (hd : d=mix t x y) (hu : u ≤ mix t a b)
    (ha : Fits x l a) (hb : Fits y l b) :
    Fits d l u := by
  apply Fits.mix_bound ht hx hy hd (by unfold mix; ring) hu _ ha hb
  have hh := mul_le_mul_of_nonneg_left (invSq_mix ht (by linarith) (by linarith) hd)
    (sq_nonneg l)
  unfold mix at hh ⊢
  unfold A₁
  simp only [div_eq_mul_inv,mul_inv_rev] at hh ⊢
  linarith only [hh]

theorem Fits.vertical (ht : t ∈ Icc (0:ℝ) 1) (hd : 0.19 < d)
    (hl : l=mix t p q) (hu : u ≤ mix t a b)
    (ha : Fits d p a) (hb : Fits d q b) :
    Fits d l u := by
  apply Fits.mix_bound ht hd hd (by unfold mix; ring) hl hu _ ha hb
  have hh := mul_le_mul_of_nonneg_right (square_mix ht hl)
    (by positivity : 0 ≤ (2*d^2)⁻¹)
  unfold mix at hh ⊢
  unfold A₁
  simp only [div_eq_mul_inv]
  linarith only [hh]

theorem Fits.bound (h : Fits d l u) (hd : 0.19 < d) :
    0.0928 * exp u ≤ F d l := by
  have hx := sub_pos.mpr hd
  have hs : 0 < √(2*π) := by positivity
  unfold Fits scale at h
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_le_iff₀ (by positivity)] at h
  have hi := mul_le_mul_of_nonneg_right h (exp_pos (-(A₁ d l))).le
  rw [add_mul,mul_assoc (1.09*π),←exp_add,add_neg_cancel,exp_zero,mul_one,
    mul_assoc (0.0928*√(2*π)),←exp_add,
    show A₂ d l u + -A₁ d l=d^2/8-l/2+u by unfold A₂; ring] at hi
  unfold F phi
  rw [show -((d/2)^2)/2= -(d^2/8) by ring,
    show -(0.011/2)-l^2/(2*d^2) = -(A₁ d l) by unfold A₁; ring]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs,←exp_add]
  apply le_of_mul_le_mul_left _ (exp_pos (d^2/8-l/2))
  rw [←mul_assoc (exp _) (exp _),←exp_add,
    show d^2/8-l/2+(-(d^2/8)+l/2) = 0 by ring,exp_zero,one_mul]
  rw [exp_add _ u] at hi
  linarith only [hi]

#print axioms Fits.bound
end AppendixE.Space

end

/-! Six rational endpoint checks for the overlap envelope. -/
noncomputable section
namespace AppendixE.Space
open Real Set AppendixA.Finish
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

private theorem corner {d l u x y : ℝ}
    (ha : exp (A₁ d l) ≤ x) (hb : exp (A₂ d l u) ≤ y)
    (h : (1.09*3.1416*x+0.0928*2.50664*y)/(d-0.19)^2 ≤
      3.14159/8-(4-3.14159)/(2*d^2)-4/3*0.00249) :
    Fits d l u := by
  have hp : π ≤ 3.1416 := pi_lt_d4.le
  have hp' : 3.14159 ≤ π := by linarith only [pi_gt_d20]
  have hs : √(2*π) ≤ 2.50664 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have ht : exp (-6) ≤ 0.00249 := by apply exp_upper <;> norm_num [trial]
  have ha' := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 1.09))
    ha (exp_pos _).le (by norm_num)
  have hb' := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 0.0928))
    hb (exp_pos _).le (by norm_num)
  unfold Fits scale factor
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  apply (div_le_div_of_nonneg_right (add_le_add ha' hb') (sq_nonneg (d-0.19))).trans
  apply h.trans
  linarith only [hp',ht,div_le_div_of_nonneg_right (sub_le_sub_left hp' 4)
    (by positivity : 0 ≤ 2*d^2)]

theorem fits₁ : Fits 4.90 1.39 0.2 := by
  apply corner (x:=1.047) (y:=13) _ _ (by norm_num) <;>
    apply exp_upper <;> norm_num [trial,A₁,A₂]
theorem fits₂ : Fits 4.90 6 0.2 := by
  apply corner (x:=2.13) (y:=2.61) _ _ (by norm_num) <;>
    apply exp_upper <;> norm_num [trial,A₁,A₂]
theorem fits₃ : Fits 5.80 1.39 0 := by
  apply corner (x:=1.035) (y:=34.63) _ _ (by norm_num) <;>
    apply exp_upper <;> norm_num [trial,A₁,A₂]
theorem fits₄ : Fits 5.80 6 0.922 := by
  apply corner (x:=1.72) (y:=14.5) _ _ (by norm_num) <;>
    apply exp_upper <;> norm_num [trial,A₁,A₂]
theorem fits₅ : Fits 6.40 2.755 0 := by
  apply corner (x:=1.10314) (y:=46.5701) _ _ (by norm_num) <;>
    apply exp_upper <;> norm_num [trial,A₁,A₂]
theorem fits₆ : Fits 6.40 6 0.649 := by
  apply corner (x:=1.57) (y:=25) _ _ (by norm_num) <;>
    apply exp_upper <;> norm_num [trial,A₁,A₂]

theorem edge_ell {d l t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hd : d=mix t 5.80 6.40) (hl : l=mix t 1.39 2.755) :
    Fits d l 0 := by
  apply Fits.mix_bound ht (by norm_num) (by norm_num) hd hl
    (by simp [mix]) _ fits₃ fits₅
  have he :
      (mix t (A₁ 5.80 1.39) (A₁ 6.40 2.755)-0.011/2)*(2*d^2)-l^2 =
      t*(1-t)*((1-t)*(1076835573/1187840000)+t*(463164453/538240000)) := by
    rw [hd,hl]
    unfold mix A₁
    ring
  have hp := ht.1
  have hu := sub_nonneg.mpr ht.2
  have hx : 0 < d := by rw [hd,mix]; linarith
  rw [A₁,add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  exact sub_nonneg.mp (he.symm ▸ (by positivity :
    0 ≤ t*(1-t)*((1-t)*(1076835573/1187840000)+t*(463164453/538240000))))

#print axioms edge_ell
end AppendixE.Space
