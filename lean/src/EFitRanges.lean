import EFitWrapper

noncomputable section
namespace AppendixE.Fit.Pair
open Set Real Scalar
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable (P : Pair)

def Checks (b : ℝ) := ∀ B : ℝ, 0 ≤ B → B < 1 →
  Criteria P.d (P.center B) B P.Ω (P.allowance b)

private theorem ymin {B : ℝ} (hb : B ∈ Icc (0:ℝ) 1) (hu : P.d ≤ 8.26)
    (hl : |P.L| ≤ 6.75) : P.d/2-B*P.slope ≤ 5 := by
  have hp := P.pd
  have hv : |B*P.slope| ≤ 6.75/P.d := by
    rw [slope,abs_mul,abs_of_nonneg hb.1,abs_div,abs_of_pos hp]
    exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hp.le) hb.2).trans
      (div_le_div_of_nonneg_right hl hp.le)
  have hm : 6.75/P.d ≤ 5-P.d/2 :=
    (div_le_iff₀ hp).mpr (by nlinarith [P.lo,mul_nonneg (sub_nonneg.mpr P.lo) (sub_nonneg.mpr hu)])
  linarith [(abs_le.mp hv).1]

theorem narrow (hd : P.d ≤ 6.4) (hl : |P.L| ≤ 4.5) : P.Checks 0.008 := by
  intro B h₀ h₁
  have hb : B ∈ Icc (0:ℝ) 1 := ⟨h₀,h₁.le⟩
  have ha : 2.9 ≤ P.d/2 := by linarith [P.lo]
  have hc : P.d/2 ≤ 3.2 := by linarith
  obtain ⟨hv,hv',hv''⟩ := param (a₀:=2.9) (w:=0.78) hb (by norm_num) ha hl (by norm_num) (by norm_num)
  have hcap : w₀ (P.d/2) (B*P.slope) ≤ P.Ω := by
    unfold w₀
    split
    · apply le_trans _ (P.radialCap (by norm_num) low.2.1 hl)
      rw [add_comm (1:ℝ)]
      exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)
    · apply le_trans _ (P.axial (by norm_num) low.2.2 (hv'' (by linarith)))
      rw [add_comm (1:ℝ)]
      exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)
  have hz := P.side (by norm_num) ha (by norm_num) (by norm_num) low.1 hv'
  exact (tabs0 _ _ ha hc hv).use (by linarith [(abs_le.mp hv).1])
    (by linarith [(abs_le.mp hv).2]) (by linarith [(abs_le.mp hv).1]) (by ring) hcap hz hb

theorem wide (hd : 6.4 ≤ P.d) (hu : P.d ≤ 8.26) (hl : |P.L| ≤ 6.75) :
    P.Checks 0.00125 := by
  intro B h₀ h₁
  have hb : B ∈ Icc (0:ℝ) 1 := ⟨h₀,h₁.le⟩
  have ha : 3.2 ≤ P.d/2 := by linarith
  have hc : P.d/2 ≤ 4.13 := by linarith
  obtain ⟨hv,hv',hv''⟩ := param (a₀:=3.2) (w:=1.055) hb (by norm_num) ha hl (by norm_num) (by norm_num)
  have hcap : w₁ (P.d/2) (B*P.slope) ≤ P.Ω := by
    unfold w₁
    split
    · apply le_trans _ (P.radialCap (by norm_num) high.2.1 hl)
      exact mul_le_mul_of_nonneg_left (E6 _ (mul_nonneg (by norm_num) (sub_nonneg.mpr ha))) (by norm_num)
    · apply le_trans _ (P.axial (by norm_num) high.2.2 (hv'' (by linarith)))
      rw [add_comm (1:ℝ)]
      exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)
  have hz := P.side (by norm_num) ha (by norm_num) (by norm_num) high.1 hv'
  exact (tabs1 _ _ ha hc hv).use (by linarith [(abs_le.mp hv).1])
    (by linarith [(abs_le.mp hv).2]) (P.ymin hb hu hl) (by ring) hcap hz hb

#print axioms narrow
#print axioms wide
end AppendixE.Fit.Pair
