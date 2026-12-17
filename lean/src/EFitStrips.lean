import EFitCoreMass

/-! All three strip geometries, including the inner-left case where
the density ratio needs the extra Gaussian factor. -/
noncomputable section
namespace AppendixE.Fit.Band
open Real MeasureTheory AppendixD Set End.Ref
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {z p q y : ℝ}

theorem right_bound (hz : 0 ≤ z) (h : z ≤ 26) : End.Ref.R z ≤ 4.1 := by
  have ht : |z+6.8| ≤ |(26:ℝ)+6.8| := by
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by norm_num)];linarith
  apply (mono_R ht).trans
  unfold End.Ref.R
  rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]
  norm_num

theorem left_bound (hz : 0 ≤ z) (h : z ≤ 26) : End.Ref.R (-z) ≤ 3.6 := by
  have ht : |-z+6.8| ≤ |(-26:ℝ)+6.8| := by
    rw [abs_of_nonpos (by norm_num : (-26:ℝ)+6.8 ≤ 0)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply (mono_R ht).trans
  unfold End.Ref.R
  rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]
  norm_num

theorem bands {Z : ℝ} (hz : 0 ≤ z) (_hm : z ≤ 26) (hb : Tilt.Centered z Z) :
    0.08*z ≤ z-Z ∧ z-Z ≤ 0.14*z ∧ z-Z ≤ 2.91 := by
  have hl := hb.near
  have hh := hb.far
  rw [min_eq_left (by linarith)] at hl
  rw [max_eq_right (by linarith)] at hh
  exact ⟨hl,hh,(abs_le.mp hb.size).2⟩

theorem right_raw (hz : z ∈ Icc (0:ℝ) 26)
    (hb : Tilt.Centered z (b z)) (hk : |k z| ≤ 0.036)
    (hl : z-p ∈ Icc 1.9 4.81) (hr : q-z ∈ Icc 1.9 4.81) :
    Raw z (mass p q) (right z) q := by
  have hz' : |z| ≤ 26 := by rw [abs_of_nonneg hz.1];exact hz.2
  have hh : 4.56 ≤ (4.81+0.14*z)^2 := by
    nlinarith only [hz.1,sq_nonneg z]
  have hy (y : ℝ) (h : y ∈ uIcc (right z) q) : y-z ∈ Icc 1.9 4.81 := by
    unfold right at h
    rcases mem_uIcc.mp h with h|h <;> constructor <;>
      linarith only [h.1,h.2,hr.1,hr.2,End.Ref.floor z,right_bound hz.1 hz.2]
  apply raw hz' hk (mass_pos (by linarith only [hl.1,hr.1])) hh (positive hz.1)
  · intro y h
    apply density hl.1 hr.1
    have hv := pow_le_pow_left₀ (by linarith only [hz.1] : 0 ≤ z+1.9)
      (show z+1.9 ≤ y by linarith only [(hy y h).1]) 2
    linarith only [hv]
  intro y h
  obtain ⟨hv,hw,_⟩ := bands hz.1 hz.2 hb
  exact sq_le_sq' (by linarith only [hz.1,hv,(hy y h).1]) (by linarith only [hw,(hy y h).2])

theorem left_out (hz : z ∈ Icc (0:ℝ) 26)
    (hb : Tilt.Centered z (b z)) (hk : |k z| ≤ 0.036)
    (hl : z-p ∈ Icc 1.9 4.81) (hr : q-z ∈ Icc 1.9 4.81) (ho : p ≤ left z) :
    Raw z (mass p q) (left z) p := by
  have hz' : |z| ≤ 26 := by rw [abs_of_nonneg hz.1];exact hz.2
  have hh : 4.56 ≤ (4.81-0.08*z)^2 := by
    nlinarith only [hz.2,sq_nonneg (26-z)]
  have hy (y : ℝ) (h : y ∈ uIcc (left z) p) : p ≤ y ∧ y ≤ z-1.9 := by
    rw [uIcc_of_ge ho] at h
    unfold left at h
    exact ⟨h.1,by linarith only [h.2,End.Ref.floor (-z)]⟩
  apply raw hz' hk (mass_pos (by linarith only [hl.1,hr.1])) hh (outward hz.2)
  · intro y h
    obtain ⟨hu,hv⟩ := hy _ h
    apply density (z:=y+1.9) (by linarith) (by linarith only [hr.1,hv])
    linarith only [hv]
  intro y h
  obtain ⟨hv,_,hw⟩ := bands hz.1 hz.2 hb
  exact sq_le_sq' (by linarith only [hv,(hy y h).1,hl.2])
    (by linarith only [hz.2,hw,(hy y h).2])

theorem left_in (hz : z ∈ Icc (0:ℝ) 26)
    (hb : Tilt.Centered z (b z)) (hk : |k z| ≤ 0.036)
    (hl : z-p ∈ Icc 1.9 4.81) (hr : q-z ∈ Icc 1.9 4.81) (ho : left z ≤ p) :
    Raw z (mass p q) (left z) p := by
  have hz' : |z| ≤ 26 := by rw [abs_of_nonneg hz.1];exact hz.2
  have hp := mass_pos (show p < q by linarith only [hl.1,hr.1])
  have hy (y : ℝ) (h : y ∈ uIcc (left z) p) : z-3.6 ≤ y ∧ y ≤ z-1.9 := by
    rw [uIcc_of_le ho] at h
    unfold left at h
    exact ⟨by linarith only [h.1,left_bound hz.1 hz.2],by linarith only [h.2,hl.1]⟩
  have he (y : ℝ) (h : y ∈ uIcc (left z) p) : (y-b z)^2 ≤ (3.6-0.08*z)^2 := by
    obtain ⟨hv,_,hw⟩ := bands hz.1 hz.2 hb
    exact sq_le_sq' (by linarith only [hv,(hy y h).1])
      (by linarith only [hz.2,hw,(hy y h).2])
  rcases _root_.le_total 4.56 ((3.6-0.08*z)^2) with hh|hh
  · refine raw hz' hk hp hh (inward hz.2) ?_ he
    intro y h
    apply density hl.1 hr.1
    have h₁ := mul_le_mul_of_nonneg_left (hy _ h).1 hz.1
    have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1.9:ℝ))
      (show 1.9 ≤ z-y by linarith only [(hy _ h).2]) 2
    linarith only [h₁,h₂]
  have hz₀ : 3.6 ≤ z := by nlinarith only [hh,sq_nonneg z]
  refine raw hz' hk hp le_rfl (middle hz.2) ?_ (fun y h => (he y h).trans hh)
  intro y h
  apply density hl.1 hr.1
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hz₀) (hy y h).1 2]

theorem paired (hz : z ∈ Icc (0:ℝ) 26) (h : Price.nominalPredictor.ReferenceBounds)
    (hl : z-p ∈ Icc 1.9 4.81) (hr : q-z ∈ Icc 1.9 4.81) :
    Raw z (mass p q) (left z) p ∧ Raw z (mass p q) (right z) q := by
  have hz' : |z| ≤ 26 := by rw [abs_of_nonneg hz.1];exact hz.2
  obtain ⟨hb,hk⟩ := h z hz'
  refine ⟨?_,right_raw hz hb hk hl hr⟩
  rcases _root_.le_total p (left z) with ho|ho
  · exact left_out hz hb hk hl hr ho
  exact left_in hz hb hk hl hr ho

theorem both (hz : |z| ≤ 26) (h : Price.nominalPredictor.ReferenceBounds)
    (hl : z-p ∈ Icc 1.9 4.81) (hr : q-z ∈ Icc 1.9 4.81) :
    End.Strip G (centeredSquare z) (G q-G p) (left z) p ∧
    End.Strip G (centeredSquare z) (G q-G p) (right z) q := by
  rcases _root_.le_total 0 z with hn|hn
  · obtain ⟨ha,hb⟩ := paired ⟨hn,(abs_le.mp hz).2⟩ h hl hr
    exact ⟨ha.strip,hb.strip⟩
  have hz' : -z ∈ Icc (0:ℝ) 26 := ⟨by linarith,by linarith only [(abs_le.mp hz).1]⟩
  obtain ⟨ha,hb⟩ := paired hz' h (p:=-q) (q:=-p)
    (by rw [show -z- -q=q-z by ring];exact hr)
    (by rw [show -p- -z=z-p by ring];exact hl)
  have h₁ := ha.mirror
  have h₂ := hb.mirror
  simp only [neg_neg,mass_refl,show -left (-z)=right z by unfold left right;rw [neg_neg];ring,
    show -right (-z)=left z by unfold left right;ring] at h₁ h₂
  exact ⟨h₂.strip,h₁.strip⟩

#print axioms both
end AppendixE.Fit.Band
