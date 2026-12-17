import ETilt
import EAccounts
noncomputable section
namespace AppendixE.Tilt
open Set Real MeasureTheory AppendixD AppendixD.Bayes AppendixD.Force
set_option maxHeartbeats 2300000
variable {p z q b : ℝ}

theorem translated (z b t : ℝ) :
    γ (z+t)*(M-(z+t-b)^2) = γ z*exp ((z-b)^2/50) *
    ((M-(t+(z-b))^2)*exp (-(b/25)*t-(t+(z-b))^2/50)) := by
  rw [gamma_ratio z (z+t),show z+t-b=t+(z-b) by ring,
    show (z^2-(z+t)^2)/50 = (z-b)^2/50+(-(b/25)*t-(t+(z-b))^2/50) by ring,exp_add]
  ring

theorem stateMoment (hl : z-p ∈ Icc (1.9:ℝ) 4.81) (hr : q-z ∈ Icc (1.9:ℝ) 4.81)
    (hd : z-b ∈ Icc (0:ℝ) 2.91) (hv : b/25 ∈ Icc ((z-b)/4.1) ((z-b)/2)) :
    (∫ x, (x-b)^2 ∂group p q) ≤ M := by
  have hp : p < q := by linarith only [hl.1,hr.1]
  let _ := group_prob hp
  have hi : Integrable (fun x => (x-b)^2) (group p q) :=
    (group_id p q).int (f:=fun x => (x-b)^2) (by fun_prop)
  suffices 0 ≤ ∫ x, M-(x-b)^2 ∂group p q by
    rwa [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      sub_nonneg] at this
  rw [integral_group]
  apply mul_nonneg ENNReal.toReal_nonneg
  simp_rw [gamma_pdf]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp.le]
  let f (x : ℝ) := γ x*(M-(x-b)^2)
  have he : (∫ x in p..q, f x) = ∫ t in (-(z-p))..(q-z), f (z+t) := by
    rw [intervalIntegral.integral_comp_add_left,show z+ -(z-p) = p by ring,
      show z+(q-z)=q by ring]
  change 0 ≤ ∫ x in p..q, f x
  rw [he]
  unfold f
  simp_rw [translated]
  rw [intervalIntegral.integral_const_mul]
  exact mul_nonneg (mul_nonneg (gamma_pos _).le (exp_pos _).le) (tilted hl hr hd hv)

structure Centered (z b : ℝ) : Prop where
  size : |z-b| ≤ 2.91
  near : min (0.08*z) (0.14*z) ≤ z-b
  far : z-b ≤ max (0.08*z) (0.14*z)

theorem Centered.mirror (h : Centered z b) : Centered (-z) (-b) := by
  have h₁ := h.near
  have h₂ := h.far
  rw [show 0.08*z= - (0.08*(-z)) by ring,show 0.14*z= - (0.14*(-z)) by ring,
    min_neg_neg] at h₁
  rw [show 0.08*z= - (0.08*(-z)) by ring,show 0.14*z= - (0.14*(-z)) by ring,
    max_neg_neg] at h₂
  exact ⟨by rw [show -z- -b = -(z-b) by ring,abs_neg];exact h.size,
    by linarith only [h₂],by linarith only [h₁]⟩

theorem Centered.positive (h : Centered z b) (hz : 0 ≤ z)
    (hl : z-p ∈ Icc (1.9:ℝ) 4.81) (hr : q-z ∈ Icc (1.9:ℝ) 4.81) :
    (∫ x, (x-b)^2 ∂group p q) ≤ M := by
  have hn := h.near
  have hf := h.far
  rw [min_eq_left (by linarith)] at hn
  rw [max_eq_right (by linarith)] at hf
  exact stateMoment (z:=z) hl hr ⟨by linarith,(abs_le.mp h.size).2⟩
    ⟨(div_le_iff₀ (by norm_num : (0:ℝ) < 4.1)).mpr (by linarith),by linarith⟩

theorem Centered.moment (h : Centered z b)
    (hl : z-p ∈ Icc (1.9:ℝ) 4.81) (hr : q-z ∈ Icc (1.9:ℝ) 4.81) :
    (∫ x, (x-b)^2 ∂group p q) ≤ M := by
  rcases _root_.le_total 0 z with hz|hz
  · exact h.positive hz hl hr
  have ht := h.mirror.positive (neg_nonneg.mpr hz) (p:=-q) (q:=-p)
    (by rw [show -z- -q = q-z by ring]; exact hr)
    (by rw [show -p- -z = z-p by ring]; exact hl)
  rw [mirror_group_integral] at ht
  simpa only [show ∀ x : ℝ, (-x- -b)^2=(x-b)^2 by intro x;ring] using ht

theorem bounded {u : Predictor} (h : Centered z (u.b z)) (hk : |u.k z| ≤ 0.036)
    (hl : z-p ∈ Icc (1.9:ℝ) 4.81) (hr : q-z ∈ Icc (1.9:ℝ) 4.81) :
    u.Bounded z p q := by
  refine ⟨hk,⟨?_,?_⟩,?_⟩
  · apply le_trans _ h.near
    apply le_min _ (min_le_left _ _)
    rcases _root_.le_total 0 z with hz|hz
    · exact (min_le_right _ _).trans (by linarith)
    exact (min_le_left _ _).trans (by linarith)
  · apply h.far.trans
    apply max_le _ (le_max_left _ _)
    rcases _root_.le_total 0 z with hz|hz
    · exact le_trans (by linarith) (le_max_left _ _)
    exact le_trans (by linarith) (le_max_right _ _)
  unfold Predictor.moment Predictor.v
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at ht
  apply (mul_le_mul_of_nonneg_left (h.moment hl hr) (sq_nonneg _)).trans
  unfold M
  linarith only [ht]

#print axioms bounded
end AppendixE.Tilt

noncomputable section
namespace AppendixE
open Set

def Predictor.ReferenceBounds (u : Predictor) := ∀ z : ℝ, |z| ≤ 26 →
  Tilt.Centered z (u.b z) ∧ |u.k z| ≤ 0.036

theorem Physical.moments {e : Edge} {u : Predictor} (he : Physical e)
    (h : u.ReferenceBounds) :
    u.Bounded e.z e.p e.q ∧ u.Bounded e.w e.q e.s := by
  have hl := he.1.within.mean
  have hd := he.1.within.gap
  unfold Edge.d at hd
  obtain ⟨hb,hk⟩ := h e.z (abs_le.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩)
  obtain ⟨hb',hk'⟩ := h e.w (abs_le.mpr
    ⟨by linarith [hl.1,hd.1],by linarith [hl.2,hd.2]⟩)
  exact ⟨Tilt.bounded hb hk ⟨by linarith [he.2.1],by linarith [he.1.first]⟩
    ⟨by linarith [he.1.link.left.1],he.1.link.left.2⟩,
    Tilt.bounded hb' hk' ⟨by linarith [he.1.link.right.1],he.1.link.right.2⟩
      ⟨by linarith [he.1.last],he.2.2⟩⟩
#print axioms Physical.moments
end AppendixE
