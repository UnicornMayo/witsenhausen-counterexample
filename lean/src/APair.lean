import APairHard
/-! The two-sided pointwise translation loss outside the central interval.
When the likelihood ratio is too large for the straight comparison, the
extra 0.062 is charged only in the range where the source margin is exact. -/
noncomputable section
namespace AppendixA.Pair
open Real
set_option maxHeartbeats 2200000

theorem credit_pair {t y h q D d z β W P N G : ℝ}
    (ht : 0 < t) (ht' : t ≤ 0.46) (hy : 2 ≤ y)
    (hh : 0 < h) (heq : h=t*y) (hw : W=exp (5-y^2)) (hb : β*(1+W) = coeff t)
    (hD : D = exp (-q)*cosh h) (hz : z = exp (-q)*sinh h) (hd : z = h+d)
    (hq : q=t^2/2) (hq' : 0 < q) (hu : q ≤ 0.106) (h8 : 8*q ≤ h^2)
    (h1 : 1 ≤ D-d) (hd' : 0 ≤ d) (hc : D-1 < z)
    (hg : G=(D-β)*(1+W))
    (hp : P = (D-1+z)^2/(D+d)) (hn : N = (D-1-z)^2/(D-d)) :
    0 < (D+d)-β ∧ 0 < (D-d)-β ∧
    ((D-1+z)^2/((D+d)-β)-(D-1+z)^2/(D+d) +
     ((D-1-z)^2/((D-d)-β)-(D-1-z)^2/(D-d)))/2 ≤ 1.062*coeff t*(h^2/t^2)/M t y := by
  have hw' : 0 < W := hw ▸ exp_pos _
  have hDp : 0 < D+d := by linarith only [h1,hd']
  have hDn : 0 < D-d := by linarith only [h1]
  have hp' := (eq_div_iff hDp.ne').mp hp
  have hn' := (eq_div_iff hDn.ne').mp hn
  have hP : 0 ≤ P+N := by rw [hp,hn]; positivity
  have hD1 : 1 ≤ D := by linarith only [h1,hd']
  have hΔ : 0 < D-1+q := by linarith only [hD1,hq']
  have hs : D^2-z^2=(exp (-q))^2 := by
    rw [hD,hz]
    linarith only [congrArg (fun x => (exp (-q))^2*x) (cosh_sq_sub_sinh_sq h)]
  have hs' : 1-(exp (-q))^2 ≤ 2*q := by
    rw [sq,← exp_add]
    linarith only [add_one_le_exp (-q + -q)]
  have hbar := paid hs hd hh.le hd' h1 hq'.le hs' hp' hn'
  have hβ : 0 < β := pos_of_mul_pos_left (hb.symm ▸ coeff_pos t ht ht') (by positivity)
  have hg' : G = D-1+q - t^2*(6.2-16*t) + W*D := by
    rw [coeff] at hb
    rw [hg]
    linarith only [hq,hb]
  have hdl := delta_comp hh hq'.le hu h8 hD rfl
  have hc1 := margin ht heq hw hw' hD1 hdl rfl hg'
    (delta_lower hh heq hq hq'.le hu hD rfl)
  have hM := M_pos ht y
  have hpos : 0 < G := by
    rcases le_total 0 (6.2-16*t) with hK|hK
    · exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hc1 hK)) (sq_nonneg _)
    rw [hg']
    linarith only [hΔ,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hK,
      mul_pos hw' (show 0 < D by linarith only [hD1])]
  have hc0 : 2*(D-1+q)*(t^2*M t y) ≤ 1.062*h^2*G := by
    rcases le_total 0 (6.2-16*t) with hK|hK
    · linarith only [hc1 hK,mul_pos (sq_pos_of_pos hh) hpos]
    exact margin_neg ht ht' heq hw hw' hD1 hdl rfl hg'
      (delta_deficit hh hq'.le hD rfl hD1) hΔ.le hK
  have hDb : 0 < D-β := pos_of_mul_pos_left (hg ▸ hpos) (by positivity)
  have hv : 0 ≤ d/(D-β) := div_nonneg hd' hDb.le
  have he1 : (D+d-β)*coeff t = β*G*(1+d/(D-β)) := by
    rw [← hb,hg]
    field_simp
    ring
  have he2 : (D-d-β)*coeff t = β*G*(1-d/(D-β)) := by
    rw [← hb,hg]
    field_simp
    ring
  by_cases hh1 : d*z < (D-1)*(D-β)
  · obtain ⟨_,hl,hi⟩ := straight hd hh hd' h1 hβ.le hc hp' hn' hh1 hP
    apply aggregate (r:=1) (coeff_pos t ht ht') hβ (by norm_num) hpos (sq_pos_of_pos ht)
       hM hDp hDn hv hl he1 he2 hp hn hbar
    · linarith only [mul_le_mul_of_nonneg_left hi hv]
    · simpa only [one_mul] using hc0
  obtain ⟨hk,hl,hi⟩ := hard_limit ht ht' hy hh heq hw hb hD hz hd hq hq' hu h1 hd'
    hDb hp' hn' hP hbar (le_of_not_gt hh1)
  apply aggregate (r:=1.062) (coeff_pos t ht ht') hβ (by norm_num) hpos (sq_pos_of_pos ht)
     hM hDp hDn hv hl he1 he2 hp hn hbar hi
  linarith only [hc1 hk]

theorem outer_algebra {t y h q D d z β W : ℝ}
    (ht : 0 < t) (ht' : t ≤ 0.46) (hy : 2 ≤ y)
    (heq : h=t*y) (hw : W=exp (5-y^2)) (hb : β*(1+W) = coeff t)
    (hD : D = exp (-q)*cosh h) (hz : z = exp (-q)*sinh h) (hd : z = h+d)
    (hq : q=t^2/2) :
    0 < (D+d)-β ∧ 0 < (D-d)-β ∧
    ((D-1+z)^2/((D+d)-β)-(D-1+z)^2/(D+d) +
     ((D-1-z)^2/((D-d)-β)-(D-1-z)^2/(D-d)))/2 ≤ 1.062*coeff t*(h^2/t^2)/M t y := by
  have hh : 0 < h := heq ▸ mul_pos ht (by linarith)
  have hq' : 0 < q := by rw [hq]; positivity
  have hu : q ≤ 0.106 := by rw [hq]; nlinarith
  have h8 : 8*q ≤ h^2 := by
    rw [hq,heq]
    linarith only [mul_le_mul_of_nonneg_left (show 4 ≤ y^2 by nlinarith) (sq_nonneg t)]
  have hd' : 0 ≤ d := by
    have ha : h ≤ z := by
      apply le_of_mul_le_mul_right _ (exp_pos q)
      rw [hz,mul_right_comm,← exp_add,neg_add_cancel,exp_zero,one_mul]
      linarith only [S3 hh.le,mul_le_mul_of_nonneg_left (exp_small hq'.le hu) hh.le,
        mul_le_mul_of_nonneg_left h8 hh.le,mul_nonneg hh.le hq'.le]
    linarith
  have h1 : D-z = exp (-h-q) := by
    rw [hD,hz,← mul_sub,cosh_sub_sinh,← exp_add]
    congr 1
    ring
  have hl : 1 ≤ D-d := by linarith only [h1,exp_floor hh.le h8,hd]
  have hc : D-1 < z := by
    linarith only [h1,exp_lt_one_iff.mpr (show -h-q < 0 by linarith)]
  exact credit_pair ht ht' hy hh heq hw hb hD hz hd hq hq' hu h8 hl hd' hc rfl rfl rfl

end AppendixA.Pair

namespace AppendixA
open Real
set_option maxHeartbeats 1800000

theorem paired_outer {t y : ℝ} (ht : 0 < t) (ht' : t ≤ 0.46) (hy : 2 ≤ y) :
    0 < denom mask (coeff t) t y ∧ 0 < denom mask (coeff t) t (-y) ∧
    (excess t y+excess t (-y))/2 ≤ 1.062*coeff t*y^2/M t y := by
  let h := t*y
  let q := t^2/2
  let D := exp (-q)*cosh h
  let z := exp (-q)*sinh h
  let d := z-h
  let β := coeff t*mask y
  have hb : β*(1+exp (5-y^2)) = coeff t := by
    unfold β mask
    field_simp
  have H := Pair.outer_algebra ht ht' hy (h:=h) (q:=q) (D:=D) (d:=d) (z:=z)
    rfl rfl hb rfl rfl (by unfold d;ring) rfl
  have hp : exp (t*y-t^2/2) = D+z := by
    change exp (h-q) = _
    rw [show h-q = -q+h by ring,exp_add,← cosh_add_sinh h,mul_add]
  have hn : exp (t*(-y)-t^2/2) = D-z := by
    rw [mul_neg]
    change exp (-h-q) = _
    rw [show -h-q = -q+ -h by ring,exp_add,← cosh_sub_sinh h,mul_sub]
  have hp' : D+z-t*y = D+d := by unfold d h;ring
  have hn' : D-z-t*(-y) = D-d := by unfold d h;ring
  have hu' : mask (-y) = mask y := by rw [mask,mask,neg_sq]
  have hr : h^2/t^2 = y^2 := by unfold h;field_simp
  simp only [excess,U,denom,baseD,hp,hn,hp',hn',hu',
    show D+z-1 = D-1+z by ring,show D-z-1 = D-1-z by ring]
  rw [hr] at H
  exact H

#print axioms paired_outer
end AppendixA
