import EFitTrialRat
import EFitFactor

/-! From a patch of certified trial bounds to the correct affine support. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def Hit (L : ℝ → ℝ) (A δ h s : ℝ) :=
  ∃ b : ℝ, 0.375*(h+δ-s)/2 ≤ b ∧ b ≤ L h ∧ A*s ≤ lowerBinary (h+δ-s) b

theorem verify (D : Patch) (hv : Valid D.B.real) (hd : D.test)
    {h s A δ K Y : ℝ} {L : ℝ → ℝ} (hf : Factor Y K)
    (hh : h ∈ Icc (D.h₀:ℝ) D.h₁) (hs : s ∈ Icc (D.s₀:ℝ) D.s₁)
    (ht : h+δ-s ∈ Icc 3.80 8.03) (hs' : 0 ≤ s)
    (ha : (D.A:ℝ)=A) (hK : (D.K:ℝ)=K) (hv' : (D.δ:ℝ)=δ)
    (hk : 0 < (D.k:ℝ)) (hA : 0 ≤ A)
    (hc : 1.6 ≤ D.l*h+D.m) (hy : D.l*h+D.m ≤ Y) (hb : D.l*h+D.m ≤ L h) :
    Hit L A δ h s := by
  have hm := D.lower hv (ha.symm ▸ hA) hk hd hh hs hs' (by rw [hv'];linarith only [ht.1])
  rw [ha,hK,hv'] at hm
  exact ⟨_,by linarith only [hc,ht.2],hb,hm.trans (hf _ _ ht hy)⟩

theorem from_hit {L : ℝ → ℝ} {A P δ l r : ℝ}
    (hA : 0 < A) (hδ : A*δ=P) (hu : r+δ ≤ 8.03)
    (hh : ∀ h s : ℝ, h ∈ Icc l r → s ∈ Icc 0 4.25 → h+δ-s ∈ Icc 3.80 8.03 → Hit L A δ h s) :
    ScalarTest L l r P A := by
  intro h hl t ht hp
  let s := h+δ-t
  have he : P+A*(h-t)=A*s := by unfold s;linarith only [hδ]
  have hs : 0 < s := pos_of_mul_pos_right (he ▸ hp) hA.le
  have h₁ : s ≤ 4.25 := by unfold s;linarith only [hl.2,ht,hu]
  have h₂ : h+δ-s=t := by unfold s;ring
  have h₃ : t ≤ 8.03 := by linarith only [h₂,hs,hl.2,hu]
  have hm := hh h s hl ⟨hs.le,h₁⟩ (by rw [h₂];exact ⟨ht,h₃⟩)
  unfold Hit at hm
  rw [h₂,←he] at hm
  exact hm

#print axioms verify
#print axioms from_hit
end AppendixE.Fit.GT
