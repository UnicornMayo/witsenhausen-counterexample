import EDelta
import EGamma

/-! Gaussian penalties at the two incident pairs and the next pair.
No derivative estimate is needed to move the large-spacing endpoints. -/
noncomputable section
namespace AppendixE
open Ref Set AppendixD.Force
set_option maxHeartbeats 1800000

def sigma (z : ℝ) := 15/1000000 * (1-(z/17)^4)
def mu (z : ℝ) := 0.068 + 0.026*(1-(z/17)^2)^3
def coeff (z : ℝ) := if 0 < z then mu z else 0.09
def D (z d : ℝ) := γ (z+d/2)
def pen (z d : ℝ) := coeff z * D z d * (d-delta z)^2
def allowance : ℝ := 15.231 / 1000000

theorem D_pos (z d : ℝ) : 0 < D z d := gamma_pos _

theorem sigma_lower {z B : ℝ} (hz : |z| ≤ B) :
    15/1000000 * (1-(B/17)^4) ≤ sigma z := by
  have h := pow_le_pow_left₀ (abs_nonneg z) hz 4
  rw [Even.pow_abs (by decide : Even (4:ℕ))] at h
  unfold sigma
  linarith only [h]

theorem mu_lower {z B : ℝ} (hz : |z| ≤ B) (hb : B ≤ 17) :
    0.068 + 0.026*(1-(B/17)^2)^3 ≤ mu z := by
  have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at h
  have hp := pow_le_pow_left₀ ((abs_nonneg z).trans hz) hb 2
  have hs : 1-(B/17)^2 ≤ 1-(z/17)^2 := by linarith only [h]
  unfold mu
  linarith only [pow_le_pow_left₀ (show 0 ≤ 1-(B/17)^2 by linarith only [hp]) hs 3]

theorem coeff_lower {z : ℝ} (hz : |z| ≤ 17) : 0.068 ≤ coeff z := by
  unfold coeff
  split
  · linarith only [mu_lower hz le_rfl]
  norm_num

theorem incident_coeff {z : ℝ} (hz : |z| ≤ 3.75) : 0.09 ≤ coeff z := by
  unfold coeff
  split
  · linarith only [mu_lower hz (by norm_num)]
  exact le_rfl

theorem sigma_pos {z : ℝ} (hz : |z| ≤ 17) : 0 ≤ sigma z := by
  linarith only [sigma_lower hz]

theorem sigma_near {z : ℝ} (hz : |z| ≤ 6.59) : 14.66/1000000 < sigma z := by
  linarith only [sigma_lower hz]

private theorem compensate {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 2) :
    s^2 ≤ (1-t/5)*(s+t)^2 := by
  have he : 0 ≤ (2*s+t) - (s+t)^2/5 := by
    nlinarith only [hs.1,ht.1,mul_nonneg (add_nonneg hs.1 ht.1)
      (show 0 ≤ 3-(s+t) by linarith [hs.2,ht.2])]
  linarith only [mul_nonneg he ht.1]

private theorem move {z d B e r v : ℝ} (hz : |z| ≤ B)
    (hd : d ∈ Icc e (e+2)) (he : 0 < e) (hu : B+d/2 ≤ 10)
    (hr : r ∈ Icc (e-1) e) (hr' : delta z ≤ r)
    (hv : v ≤ γ (B+e/2)) (hv' : 0 ≤ v) :
    v*(e-r)^2 ≤ D z d*(d-delta z)^2 := by
  have ht : d-e ∈ Icc (0:ℝ) 2 := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hw := compensate (s:=e-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ ht
  rw [show e-r+(d-e)=d-r by ring] at hw
  have hx : v*(1-(d-e)/5) ≤ D z d := by
    have hg := gamma_support (x:=B+d/2) hv' hv
    have hh : 1-(d-e)/5 ≤ 1+((B+e/2)^2-(B+d/2)^2)/50 := by
      linarith only [mul_nonneg ht.1 (show 0 ≤ 20-(B+d/2+B+e/2) by linarith [hd.1])]
    apply ((mul_le_mul_of_nonneg_left hh hv').trans hg).trans
    exact gamma_anti (abs_le.mpr ⟨by linarith [(abs_le.mp hz).1, hd.1],by linarith [(abs_le.mp hz).2]⟩)
  calc
    _ ≤ v*((1-(d-e)/5)*(d-r)^2) := mul_le_mul_of_nonneg_left hw hv'
    _ = v*(1-(d-e)/5)*(d-r)^2 := by ring
    _ ≤ _ := mul_le_mul hx (pow_le_pow_left₀ (by linarith [hr.2,hd.1])
      (by linarith) 2) (sq_nonneg _) (D_pos _ _).le

private theorem compare {z d w u : ℝ} (hc : w ≤ coeff z) (hp : 0 ≤ w)
    (ha : u ≤ D z d*(d-delta z)^2) (hv : allowance < w*u) : allowance < pen z d := by
  unfold pen
  rw [mul_assoc]
  exact hv.trans_le ((mul_le_mul_of_nonneg_left ha hp).trans
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (D_pos _ _).le (sq_nonneg _))))

theorem first_left {b d : ℝ} (hb : b ∈ Icc 0 3.75) (hd : d ∈ Icc 6.4 8.26)
    (hc : pen (-b) d < allowance) : d ∈ Ioo 6.46 6.59 := by
  have hk := incident_coeff (z:=-b) (by rw [abs_neg,abs_of_nonneg hb.1]; exact hb.2)
  constructor
  · by_contra! h
    have hu : 0.06475 ≤ D (-b) d := at_lower.trans
      (gamma_anti (abs_le.mpr ⟨by linarith [hb.2,hd.1], by linarith [hb.1]⟩))
    have hv : 0.052^2 ≤ (d-delta (-b))^2 := by
      rw [← neg_sq (d-delta (-b))]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [delta_lower (-b)]) _
    exact hc.asymm (compare hk (by norm_num) (mul_le_mul hu hv (by norm_num) (D_pos _ _).le)
      (by norm_num [allowance]))
  by_contra! h
  have hu := upper_left (z:=-b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hv : 0.06420*(6.59-6.5385)^2 ≤ D (-b) d*(d-delta (-b))^2 := by
    have hm := gamma_support (x:=d/2) (a:=3.295) (v:=0.06420) (by norm_num) at_left
    have hg : 0.06420*(1-(d-6.59)/5) ≤ D (-b) d := by
      have he : γ (d/2) ≤ D (-b) d := gamma_anti
        (abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩)
      linarith only [he,hm,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd.2),h]
    have hs := compensate (s:=6.59-6.5385) (t:=d-6.59) ⟨by norm_num,by norm_num⟩
      ⟨by linarith,by linarith [hd.2]⟩
    have hh := mul_le_mul hg (pow_le_pow_left₀ (by linarith : 0 ≤ 6.59-6.5385+(d-6.59))
      (show 6.59-6.5385+(d-6.59) ≤ d-delta (-b) by linarith) 2) (sq_nonneg _) (D_pos _ _).le
    linarith only [hs,hh]
  exact hc.asymm (compare hk (by norm_num) hv (by norm_num [allowance]))

theorem first_right {b d : ℝ} (hb : b ∈ Icc 0 3.75) (hd : d ∈ Icc 6.4 8.26)
    (hc : pen b d < allowance) : d < 6.70 := by
  by_contra! h
  have hg : |b| ≤ 3.75 := by rw [abs_of_nonneg hb.1]; exact hb.2
  have hv := move hg (d:=d) (e:=6.70) ⟨h, by linarith [hd.2]⟩ (by norm_num) (by linarith [hd.2])
    ⟨by norm_num,by norm_num⟩ (upper_right hb).le (v:=0.02910)
    (by rw [show (3.75:ℝ)+6.70/2=7.10 by norm_num]; exact at_right) (by norm_num)
  exact hc.asymm (compare (incident_coeff hg) (by norm_num) hv (by norm_num [allowance]))

theorem third {z d : ℝ} (hz : z ∈ Icc 2.71 6.59) (hd : d ∈ Icc 6.4 8.26)
    (hc : pen z d < allowance) : d < 7 := by
  by_contra! h
  have hu := coeff_lower (z:=z) (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have he : 0.00798 ≤ D z d := at_third.trans (gamma_anti
    (abs_le.mpr ⟨by linarith [hz.1,hd.1],by linarith [hz.2,hd.2]⟩))
  have hs : (0.26:ℝ)^2 ≤ (d-delta z)^2 := pow_le_pow_left₀ (by norm_num)
    (by linarith [upper_third (z:=z) ⟨by linarith [hz.1],hz.2⟩]) _
  exact hc.asymm (compare hu (by norm_num) (mul_le_mul he hs (by norm_num) (D_pos _ _).le)
    (by norm_num [allowance]))

#print axioms first_left
#print axioms first_right
#print axioms third
end AppendixE
