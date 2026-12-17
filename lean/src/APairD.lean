import APairMass
noncomputable section
namespace AppendixA.Pair
open Real
set_option maxHeartbeats 1000000

theorem delta_lower {h t y q D Δ : ℝ}
    (hh : 0 < h) (he : h=t*y) (hq : q=t^2/2)
    (h1 : 0 ≤ q) (h2 : q ≤ 0.106)
    (hD : D = exp (-q)*cosh h) (hΔ : Δ = D-1+q)
    (hy : 6.75 ≤ y^2) : h^2/2 ≤ Δ := by
  have hh' : 6.75*q ≤ h^2/2 := by
    rw [he,hq]
    linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have hc : 12*q ≤ (1-q)*h^2 := by
    linarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1-q by linarith),
      mul_le_mul_of_nonneg_right h2 h1,h1]
  rw [hΔ,hD]
  linarith only [mul_nonneg (C4 hh.le) (show 0 ≤ 1-q by linarith),
    mul_le_mul_of_nonneg_right (add_one_le_exp (-q)) (cosh_pos h).le,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h)]

theorem delta_deficit {h q D Δ : ℝ}
    (hh : 0 < h) (hq : 0 ≤ q)
    (hD : D = exp (-q)*cosh h) (hΔ : Δ = D-1+q) (h1 : 1 ≤ D) :
    Δ-h^2/2 ≤ Δ*(h^2/2)/6 := by
  have h2 : 0 ≤ Δ := by linarith
  by_cases h3 : h^2 ≤ 12
  · have h4 : Δ ≤ cosh h - 1 := by
      have hc : D*exp q = cosh h := by rw [hD,mul_right_comm,← exp_add,neg_add_cancel,exp_zero,one_mul]
      linarith only [hΔ,hc,mul_le_mul_of_nonneg_left (add_one_le_exp q) (by linarith : 0 ≤ D),
        mul_le_mul_of_nonneg_left h1 hq]
    linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1-h^2/12 by linarith),C_upper hh.le]
  · linarith [mul_le_mul_of_nonneg_left (not_le.mp h3).le h2,sq_nonneg h]

theorem delta_comp {h q D Δ : ℝ} (hh : 0 < h) (hq : 0 ≤ q) (hu : q ≤ 0.106)
    (he : 8*q ≤ h^2) (hD : D = exp (-q)*cosh h)
    (hΔ : Δ = D-1+q) : Δ ≤ D*(h^2/2) := by
  have hD' : 1+q/5 ≤ D := by
    rw [hD]
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-q)) (cosh_pos h).le,
      mul_le_mul_of_nonneg_left (show 4*q ≤ cosh h-1 by linarith [C2 hh.le]) (show 0 ≤ 1-q by linarith),
      mul_le_mul_of_nonneg_left hu hq,hq]
  have hdef := delta_deficit hh hq hD hΔ (by linarith)
  have ha : 1+Δ/6 ≤ D := by linarith
  linarith only [hdef,mul_le_mul_of_nonneg_left ha (sq_nonneg h)]

theorem margin {h t y Δ D K G W : ℝ}
    (ht : 0 < t) (he : h=t*y) (hw : W=exp (5-y^2)) (hw' : 0 < W)
    (hd : 1 ≤ D) (hl : Δ ≤ D*(h^2/2))
    (hk : K=6.2-16*t) (hg : G=Δ-t^2*K+W*D)
    (hu : 6.75 ≤ y^2 → h^2/2 ≤ Δ)
    (hk' : 0 ≤ K) : 2*Δ*(t^2*M t y) ≤ h^2*G := by
  have hm : t^2*M t y = W+h^2/2-t^2*K := by
    rw [M,hw,he,hk]
    field_simp
  rw [hm,hg]
  rcases le_total (h^2/2) Δ with h1|h1
  · linarith only [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sq_nonneg t) hk'),
      mul_le_mul_of_nonneg_left hl hw'.le]
  have h2 : t^2*K ≤ W ∨ h^2/2 ≤ Δ := by
    by_cases hy : 6.75 ≤ y^2
    · exact Or.inr (hu hy)
    left
    rw [hk,hw]
    exact (coeffScaled ht).le.trans (negExp175.le.trans (exp_monotone (by linarith)))
  rcases h2 with h2|h2
  · linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg (sq_nonneg h) hw'.le)]
  · linarith only [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg (sq_nonneg t) hk'),
      mul_le_mul_of_nonneg_left hl hw'.le]

theorem margin_neg {h t y Δ D K G W : ℝ}
    (ht : 0 < t) (ht' : t ≤ 0.46) (he : h=t*y) (hw : W=exp (5-y^2)) (hw' : 0 < W)
    (hd : 1 ≤ D) (hl : Δ ≤ D*(h^2/2))
    (hk : K=6.2-16*t) (hg : G=Δ-t^2*K+W*D)
    (hu : Δ-h^2/2 ≤ Δ*(h^2/2)/6)
    (hp : 0 ≤ Δ)
    (hk' : K ≤ 0) : 2*Δ*(t^2*M t y) ≤ 1.062*h^2*G := by
  have hm : t^2*M t y = W+h^2/2-t^2*K := by
    rw [M,hw,he,hk]
    field_simp
  have h1 : 0 ≤ -(t^2*K) := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hk']
  have h2 : -(t^2*K) ≤ 0.372 := by
    have ht2 : t^2 ≤ 0.46^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left (show -K ≤ 1.16 by linarith) (sq_nonneg t),ht2]
  have h3 : Δ ≤ G := by linarith [mul_nonneg hw'.le (show 0 ≤ D by linarith)]
  rw [hm]
  have h4 : 2*Δ*(W+h^2/2-t^2*K) ≤ 1.062*h^2*(Δ-t^2*K+W*D) := by
    rw [hg] at h3
    linarith only [mul_le_mul_of_nonneg_left hu h1,mul_le_mul_of_nonneg_left hl hw'.le,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg h) hp),mul_le_mul_of_nonneg_left h3 (sq_nonneg h)]
  rw [hg]
  exact h4

end AppendixA.Pair
