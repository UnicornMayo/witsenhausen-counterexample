import EOddsFBand

noncomputable section
namespace AppendixE.Odds.Arc
open Real Set Fit.Pair
set_option maxHeartbeats 2600000

variable {d₀ d₁ l h f g d L σ B : ℝ}

theorem FBand.model (hF : FBand d₀ d₁ l h f g) (hd : d ∈ Icc d₀ d₁)
    (hl : L ∈ Icc l h) (hs : σ = sigma d₀ d L) (hb : B ∈ Icc (0:ℝ) 1) :
    let x := d/2+B*(L/d)
    (0 ≤ σ*F₂ d x B ∧ σ*F₂ d x B ≤ d*f) ∧
     0 ≤ σ*F₃ d x B ∧ σ*F₃ d x B ≤ d*g := by
  let r := d₀/d
  let S := max 0 h/d₀
  let v := B*(L/d)
  let x := d/2+v
  let y := d/2-v
  have ha : 0 < d₀ := by linarith only [hF.pos]
  have hp := ha.trans_le hd.1
  have hq := hp.trans_le hd.2
  have hσ : 0 < σ := hs.symm ▸ sigma_pos hp ha L
  have hr : r ∈ Icc (d₀/d₁) 1 :=
    ⟨div_le_div_of_nonneg_left ha.le hp hd.2,(div_le_one hp).mpr hd.1⟩
  have hrp : 0 < r := div_pos ha hp
  have hrd : r*d = d₀ := div_mul_cancel₀ _ hp.ne'
  have ht : |L| ≤ d₀ := abs_le.mpr ⟨hF.absL.trans hl.1,hl.2.trans hF.absH⟩
  have h₀ : |v| ≤ 1 := by
    rw [show v=B*(L/d) by rfl,abs_mul,abs_of_nonneg hb.1,abs_div,abs_of_pos hp]
    exact mul_le_one₀ hb.2 (by positivity) ((div_le_one hp).mpr (ht.trans hd.1))
  have hv : min 0 l/d₀ ≤ v := by
    have hl' : min 0 l ≤ B*L := by
      rcases _root_.le_total 0 L with hz|hz
      · exact (min_le_left _ _).trans (mul_nonneg hb.1 hz)
      exact (min_le_right _ _).trans (hl.1.trans
        (by simpa using mul_le_mul_of_nonpos_right hb.2 hz))
    unfold v
    rw [←mul_div_assoc,div_le_div_iff₀ ha hp]
    linarith only [mul_le_mul_of_nonneg_right hl' ha.le,
      mul_le_mul_of_nonpos_left hd.1 (min_le_left (0:ℝ) l)]
  have hS : 0 ≤ S := div_nonneg (le_max_left _ _) ha.le
  have hv' : v ≤ S := by
    have hl' : B*L ≤ max 0 h := by
      rcases _root_.le_total 0 L with hz|hz
      · exact (mul_le_of_le_one_left hz hb.2).trans (hl.2.trans (le_max_right _ _))
      exact (mul_nonpos_of_nonneg_of_nonpos hb.1 hz).trans (le_max_left _ _)
    unfold v S
    rw [←mul_div_assoc,div_le_div_iff₀ hp ha]
    linarith only [mul_le_mul_of_nonneg_right hl' ha.le,
      mul_le_mul_of_nonneg_left hd.1 (le_max_left (0:ℝ) h)]
  have hx : 2.2 ≤ x := by unfold x; linarith only [hF.gap,hv,hd.1]
  have hy : y ≤ 5.2 := by unfold y; linarith only [hd.2,hF.cap,(abs_le.mp h₀).1]
  have hv₂ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs] at hv₂
  have hxy : 7 ≤ x*y := by unfold x y; nlinarith only [hF.pos,hd.1,hv₂]
  have hxy' : r^2*(x*y) ≤ (d₀/2)^2 := by
    unfold x y
    linarith only [sq_nonneg (r*v),congrArg (fun z : ℝ => z^2) hrd]
  have he : d=x+y := by unfold x y;ring
  have hz : r*(x-y) ≤ 2*S := by
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left hv' hrp.le,mul_le_mul_of_nonneg_right hr.2 hS]
  obtain ⟨hl₂,hl₃⟩ := low_pair hx hy hxy hb he
  obtain ⟨hu₂,hu₃⟩ := high_pair (H:=d₀/2) hr (div_pos ha hq) (by linarith only [hF.pos])
    hS (by linarith only [hx]) hb he (by rw [←he,hrd];ring) hz hxy'
  have hs₃ : σ ≤ r^3 := hs.trans_le (sigma_cube hF.pos hd.1 ht)
  have hs₂ : σ ≤ r^2 := hs₃.trans (by rw [show r^3=r^2*r by ring];exact mul_le_of_le_one_right (sq_nonneg r) hr.2)
  refine ⟨⟨mul_nonneg hσ.le hl₂,?_⟩,mul_nonneg hσ.le hl₃,?_⟩
  · apply (mul_le_mul_of_nonneg_right hs₂ hl₂).trans
    apply le_of_mul_le_mul_left _ hrp
    linarith only [hu₂.trans hF.second,congrArg (fun z => z*f) hrd]
  apply (mul_le_mul_of_nonneg_right hs₃ hl₃).trans
  apply le_of_mul_le_mul_left _ hrp
  linarith only [hu₃.trans hF.third,congrArg (fun z => z*g) hrd]

#print axioms FBand.model
end AppendixE.Odds.Arc
