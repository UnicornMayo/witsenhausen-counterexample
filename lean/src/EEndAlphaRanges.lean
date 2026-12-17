import EEndLog

/-! Convert affine and squared inequalities at the ends of a range of
means to the hypotheses of the heat price support. -/
noncomputable section
namespace AppendixE.End.Ref.Log
open MeasureTheory Real Set
set_option maxHeartbeats 2400000

theorem arbitrary {z : ℝ} (hl : -26 ≤ z) (hu : z ≤ 10) (hq : 0 ≤ right z) :
    -L z ≤ 0.19 := by
  have hh : |N z| ≤ 26 := by
    rw [abs_le]
    exact ⟨by linarith [gap_lower z],(mono_N.monotone hu).trans
      (by linarith [below (z:=10) (by norm_num) (by norm_num)])⟩
  have hw : width (N z) ≤ 7.68 := by
    have he := (Shape.sizes hh).2.2.2
    unfold Shape.w at he;linarith
  rcases _root_.le_total (right z) 7.6 with h|h
  · have hs := support hq _ (first hq h)
    rw [show (width (N z)-6.488)/6.488 = (width (N z)-6.488)*125/811 by ring] at hs
    linarith
  have hs := support hq _ (second (right z))
  rw [show (width (N z)-6.488)/6.488 = (width (N z)-6.488)*125/811 by ring] at hs
  linarith

theorem odds_right {z W g l : ℝ} (hz : z ∈ Icc (0:ℝ) 10)
    (hw : width z ≤ W) (hg : right z ≤ g) (hl : l ≤ -g*W/25) :
    -L z ∈ Icc l 0.19 := by
  have hq : 0 ≤ right z := by unfold right;linarith [floor z,hz.1]
  have hp := center_mass_le hq
  have hh := mul_le_mul hg hw (by linarith [width_bound z]) (hq.trans hg)
  exact ⟨by linarith only [hl,hp,hh],arbitrary (by linarith [hz.1]) hz.2 hq⟩

def Layer (p q W l u : ℝ) :=
  (p < 0 → l ≤ p*W/25 ∧ 0.19 ≤ u) ∧
  (0 ≤ q → q*W/25 ≤ u ∧
    ((q ≤ 7.6 ∧ l ≤ 0.096*p-(W-6.488)/6.488) ∨
    l ≤ 6.488*(p-3.244)/25-(W-6.488)/6.488))

theorem odds_left {z p q W l u : ℝ} (hz : z ∈ Icc (0:ℝ) 26)
    (hw : width z ≤ W) (hp : left z ∈ Icc p q) (ht : Layer p q W l u) :
    -L (-z) ∈ Icc l u := by
  have he : right (-z) = -left z := by unfold right left;ring
  rcases lt_or_ge (left z) 0 with hs|hs
  · obtain ⟨h₁,h₂⟩ := ht.1 (hp.1.trans_lt hs)
    have hh : 0 ≤ right (-z) := by linarith
    have hf := center_mass_le hh
    rw [he,show width (-z)=width z by unfold width;rw [neg_neg,add_comm]] at hf
    refine ⟨?_, (arbitrary (by linarith [hz.2]) (by linarith [hz.1]) hh).trans h₂⟩
    linarith only [hf,h₁,mul_le_mul_of_nonpos_left hw hs.le,
      mul_le_mul_of_nonneg_right hp.1 (by linarith [width_bound z] : 0 ≤ W)]
  let y := -N (-z)
  have hn : N y = z := by unfold y;rw [reflected,neg_neg]
  have hr : right y = left z := by rw [←step,hn]
  have hu : 0 ≤ right y := by linarith
  rw [←flip_log]
  change L y ∈ Icc l u
  obtain ⟨h₁,h₂⟩ := ht.2 (hs.trans hp.2)
  constructor
  · rcases h₂ with ⟨ha,hb⟩|hb
    · have hg := support hu _ (first hu (by linarith [hp.2]))
      rw [hn,hr] at hg
      exact hb.trans (le_trans (add_le_add
        (mul_le_mul_of_nonneg_left hp.1 (by norm_num : (0:ℝ) ≤ 0.096))
        (neg_le_neg (div_le_div_of_nonneg_right (sub_le_sub hw le_rfl) (by norm_num)))) hg)
    have hg := support hu _ (second (right y))
    rw [hn,hr] at hg
    have hh := div_le_div_of_nonneg_right (sub_le_sub hw (le_refl (6.488:ℝ))) (by norm_num : (0:ℝ) ≤ 6.488)
    linarith only [hb,hg,hh,hp.1]
  have hy : width y ≤ W := (width_mono ((center_left hu).trans_eq hn)).trans hw
  apply le_trans (center_mass_le hu)
  rw [hr]
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul hp.2 hy
    (by linarith [width_bound y]) (hs.trans hp.2)) (by norm_num)) h₁

theorem bottom {z d : ℝ} (h : d < R z+R (-z-d)) : d ≤ N z-z := by
  have he := (AppendixE.Ref.lt_delta (z:=z) (d:=d)).mpr h
  unfold N AppendixE.Ref.next
  linarith

theorem left_low {x z d : ℝ} (hl : x ≤ z) (hx : 6.8 ≤ x) (hd : d ≤ 7.44)
    (hs : d < R (-x)+R (x-d)) : d ≤ N (-z)- -z := by
  apply bottom
  rw [neg_neg]
  have h₁ : R (-x) ≤ R (-z) := mono_R (by rw [abs_of_nonpos (by linarith : -x+6.8 ≤ 0),
    abs_of_nonpos (by linarith : -z+6.8 ≤ 0)];linarith)
  have h₂ : R (x-d) ≤ R (z-d) := mono_R (by rw [abs_of_pos (by linarith : 0 < x-d+6.8),
    abs_of_pos (by linarith : 0 < z-d+6.8)];linarith)
  linarith

theorem right_low {x z d : ℝ} (hl : x ≤ z) (hx : 0 ≤ x) (hd : 6.8 ≤ x+d)
    (hs : d < R x+R (-x-d)) : d ≤ N z-z := by
  apply bottom
  have h₁ : R x ≤ R z := mono_R (by rw [abs_of_pos (by linarith : 0 < x+6.8),
    abs_of_pos (by linarith : 0 < z+6.8)];linarith)
  have h₂ : R (-x-d) ≤ R (-z-d) := mono_R (by rw [abs_of_nonpos (by linarith : -x-d+6.8 ≤ 0),
    abs_of_nonpos (by linarith : -z-d+6.8 ≤ 0)];linarith)
  linarith

theorem low (z : ℝ) : 6.512 ≤ N z-z := by
  unfold N AppendixE.Ref.next
  linarith [AppendixE.Ref.delta_lower z]

theorem hi {z x y d : ℝ} (hz : z ∈ Icc x y)
    (hx : R x+R (-x-d) < d) (hy : R y+R (-y-d) < d) : N z-z ≤ d := by
  have hh := AppendixE.Ref.upper_end (d:=d) hx hy hz
  unfold N AppendixE.Ref.next
  linarith

theorem rlo {z t : ℝ} (h : (t-2.244)^2 ≤ 1+((z+6.8)*5/106)^2) : t ≤ R z := by
  rw [R,←sub_le_iff_le_add']
  exact le_sqrt_of_sq_le h

theorem rhi {z t : ℝ} (hp : 2.244 ≤ t)
    (h : 1+((z+6.8)*5/106)^2 ≤ (t-2.244)^2) : R z ≤ t := by
  rw [R,←le_sub_iff_add_le',sqrt_le_left (by linarith)]
  exact h

theorem tested {a b p u v : ℝ} (hp : 0 ≤ p) (hv : 0 < v)
    (ht : 0 ≤ AppendixA.Finish.trial ((b^2-u)/2))
    (he : 1 ≤ v*(AppendixA.Finish.trial ((b^2-u)/2))^32)
    (hh : p*v ≤ 0.626*Heat.Support.poly a u) : Heat.Support.Test a b p u :=
  (mul_le_mul_of_nonneg_left (AppendixA.Finish.exp_upper hv ht he) hp).trans hh

#print axioms odds_left
end AppendixE.End.Ref.Log
