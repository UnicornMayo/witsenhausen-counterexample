import EPlanel1
import EPlaner1
import EPlanel2
import EPlaner2
import EPlanel3
import EPlaner3
import EPlanel4
import EPlaner4
import EPlanel5
import EPlaner5
import EPlanel6
import EPlaner6
import EHeatSign
import EOddsInputs
import EOddsRegions

/-! The twelve heat bounds on the actual six regions for the switches. -/
noncomputable section
namespace AppendixE.Odds.Intv
open Set Laplace
set_option maxHeartbeats 3400000
set_option maxRecDepth 7800
variable {e : Edge} {c : Cuts}

private theorem base1 (h : R₁ e c) : 5.8 ≤ e.d ∧ e.d ≤ 8.26 ∧
    |logRatio c| ≤ e.d*(e.d/2-2.2) := by
  obtain ⟨hl,hu⟩ := h.spacing
  obtain ⟨ha,hb⟩ := h.ratio
  have ht := sq_nonneg (e.d-5.8)
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem alphaL1 (h : R₁ e c) :
    End.Heat.alpha e.d (logRatio c) ∈ Icc (0:ℝ) (val l1.a) ∧
    End.Heat.beta e.d (logRatio c) ∈ Icc (0:ℝ) (val l1.β) := by
  obtain ⟨hl,hu,hc⟩ := base1 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planel12 chargel12 hp h.spacing.1 (h.ratio.1)
  have hb := beta_cap planel13 chargel13 hp h.spacing.1 (h.ratio.1)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu hc
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,l1,D]

theorem alphaR1 (h : R₁ e c) :
    End.Heat.alpha e.d (-logRatio c) ∈ Icc (0:ℝ) (val r1.a) ∧
    End.Heat.beta e.d (-logRatio c) ∈ Icc (0:ℝ) (val r1.β) := by
  obtain ⟨hl,hu,hc⟩ := base1 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planer12 charger12 hp h.spacing.1 (neg_le_neg h.ratio.2)
  have hb := beta_cap planer13 charger13 hp h.spacing.1 (neg_le_neg h.ratio.2)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu (by rwa [abs_neg] : |-logRatio c| ≤ e.d*(e.d/2-2.2))
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,r1,D]

private theorem base2 (h : R₂ e c) : 5.8 ≤ e.d ∧ e.d ≤ 8.26 ∧
    |logRatio c| ≤ e.d*(e.d/2-2.2) := by
  obtain ⟨hl,hu⟩ := h.spacing
  obtain ⟨ha,hb⟩ := h.ratio
  have ht := sq_nonneg (e.d-5.8)
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem alphaL2 (h : R₂ e c) :
    End.Heat.alpha e.d (logRatio c) ∈ Icc (0:ℝ) (val l2.a) ∧
    End.Heat.beta e.d (logRatio c) ∈ Icc (0:ℝ) (val l2.β) := by
  obtain ⟨hl,hu,hc⟩ := base2 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planel22 chargel22 hp h.spacing.1 (h.ratio.1)
  have hb := beta_cap planel23 chargel23 hp h.spacing.1 (h.ratio.1)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu hc
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,l2,D]

theorem alphaR2 (h : R₂ e c) :
    End.Heat.alpha e.d (-logRatio c) ∈ Icc (0:ℝ) (val r2.a) ∧
    End.Heat.beta e.d (-logRatio c) ∈ Icc (0:ℝ) (val r2.β) := by
  obtain ⟨hl,hu,hc⟩ := base2 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planer22 charger22 hp h.spacing.1 (neg_le_neg h.ratio.2)
  have hb := beta_cap planer23 charger23 hp h.spacing.1 (neg_le_neg h.ratio.2)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu (by rwa [abs_neg] : |-logRatio c| ≤ e.d*(e.d/2-2.2))
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,r2,D]

private theorem base3 (h : R₃ e c) : 5.8 ≤ e.d ∧ e.d ≤ 8.26 ∧
    |logRatio c| ≤ e.d*(e.d/2-2.2) := by
  obtain ⟨hl,hu⟩ := h.spacing
  obtain ⟨ha,hb⟩ := h.ratio
  have ht := sq_nonneg (e.d-6.1)
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem alphaL3 (h : R₃ e c) :
    End.Heat.alpha e.d (logRatio c) ∈ Icc (0:ℝ) (val l3.a) ∧
    End.Heat.beta e.d (logRatio c) ∈ Icc (0:ℝ) (val l3.β) := by
  obtain ⟨hl,hu,hc⟩ := base3 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planel32 chargel32 hp h.spacing.1 (h.ratio.1)
  have hb := beta_cap planel33 chargel33 hp h.spacing.1 (h.ratio.1)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu hc
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,l3,D]

theorem alphaR3 (h : R₃ e c) :
    End.Heat.alpha e.d (-logRatio c) ∈ Icc (0:ℝ) (val r3.a) ∧
    End.Heat.beta e.d (-logRatio c) ∈ Icc (0:ℝ) (val r3.β) := by
  obtain ⟨hl,hu,hc⟩ := base3 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planer32 charger32 hp h.spacing.1 (neg_le_neg h.ratio.2)
  have hb := beta_cap planer33 charger33 hp h.spacing.1 (neg_le_neg h.ratio.2)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu (by rwa [abs_neg] : |-logRatio c| ≤ e.d*(e.d/2-2.2))
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,r3,D]

private theorem base4 (h : R₄ e c) : 5.8 ≤ e.d ∧ e.d ≤ 8.26 ∧
    |logRatio c| ≤ e.d*(e.d/2-2.2) := by
  obtain ⟨hl,hu⟩ := h.spacing
  obtain ⟨ha,hb⟩ := h.ratio
  have ht := sq_nonneg (e.d-6.4)
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem alphaL4 (h : R₄ e c) :
    End.Heat.alpha e.d (logRatio c) ∈ Icc (0:ℝ) (val l4.a) ∧
    End.Heat.beta e.d (logRatio c) ∈ Icc (0:ℝ) (val l4.β) := by
  obtain ⟨hl,hu,hc⟩ := base4 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planel42 chargel42 hp h.spacing.1 (h.ratio.1)
  have hb := beta_cap planel43 chargel43 hp h.spacing.1 (h.ratio.1)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu hc
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,l4,D]

theorem alphaR4 (h : R₄ e c) :
    End.Heat.alpha e.d (-logRatio c) ∈ Icc (0:ℝ) (val r4.a) ∧
    End.Heat.beta e.d (-logRatio c) ∈ Icc (0:ℝ) (val r4.β) := by
  obtain ⟨hl,hu,hc⟩ := base4 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planer42 charger42 hp h.spacing.1 (neg_le_neg h.ratio.2)
  have hb := beta_cap planer43 charger43 hp h.spacing.1 (neg_le_neg h.ratio.2)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu (by rwa [abs_neg] : |-logRatio c| ≤ e.d*(e.d/2-2.2))
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,r4,D]

private theorem base5 (h : R₅ e c) : 5.8 ≤ e.d ∧ e.d ≤ 8.26 ∧
    |logRatio c| ≤ e.d*(e.d/2-2.2) := by
  obtain ⟨hl,hu⟩ := h.spacing
  obtain ⟨ha,hb⟩ := h.ratio
  have ht := sq_nonneg (e.d-6.4)
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem alphaL5 (h : R₅ e c) :
    End.Heat.alpha e.d (logRatio c) ∈ Icc (0:ℝ) (val l5.a) ∧
    End.Heat.beta e.d (logRatio c) ∈ Icc (0:ℝ) (val l5.β) := by
  obtain ⟨hl,hu,hc⟩ := base5 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planel52 chargel52 hp h.spacing.1 (h.ratio.1)
  have hb := beta_cap planel53 chargel53 hp h.spacing.1 (h.ratio.1)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu hc
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,l5,D]

theorem alphaR5 (h : R₅ e c) :
    End.Heat.alpha e.d (-logRatio c) ∈ Icc (0:ℝ) (val r5.a) ∧
    End.Heat.beta e.d (-logRatio c) ∈ Icc (0:ℝ) (val r5.β) := by
  obtain ⟨hl,hu,hc⟩ := base5 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planer52 charger52 hp h.spacing.1 (neg_le_neg h.ratio.2)
  have hb := beta_cap planer53 charger53 hp h.spacing.1 (neg_le_neg h.ratio.2)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu (by rwa [abs_neg] : |-logRatio c| ≤ e.d*(e.d/2-2.2))
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,r5,D]

private theorem base6 (h : R₆ e c) : 5.8 ≤ e.d ∧ e.d ≤ 8.26 ∧
    |logRatio c| ≤ e.d*(e.d/2-2.2) := by
  obtain ⟨hl,hu⟩ := h.spacing
  obtain ⟨ha,hb⟩ := h.ratio
  have ht := sq_nonneg (e.d-6.75)
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem alphaL6 (h : R₆ e c) :
    End.Heat.alpha e.d (logRatio c) ∈ Icc (0:ℝ) (val l6.a) ∧
    End.Heat.beta e.d (logRatio c) ∈ Icc (0:ℝ) (val l6.β) := by
  obtain ⟨hl,hu,hc⟩ := base6 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planel62 chargel62 hp h.spacing.1 (h.ratio.1)
  have hb := beta_cap planel63 chargel63 hp h.spacing.1 (h.ratio.1)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu hc
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,l6,D]

theorem alphaR6 (h : R₆ e c) :
    End.Heat.alpha e.d (-logRatio c) ∈ Icc (0:ℝ) (val r6.a) ∧
    End.Heat.beta e.d (-logRatio c) ∈ Icc (0:ℝ) (val r6.β) := by
  obtain ⟨hl,hu,hc⟩ := base6 h
  have hp : 0 < e.d := by linarith
  have ha := alpha_cap planer62 charger62 hp h.spacing.1 (neg_le_neg h.ratio.2)
  have hb := beta_cap planer63 charger63 hp h.spacing.1 (neg_le_neg h.ratio.2)
  obtain ⟨h1,h2⟩ := Barrier.signs hl hu (by rwa [abs_neg] : |-logRatio c| ≤ e.d*(e.d/2-2.2))
  refine ⟨⟨h1,ha.trans ?_⟩,h2,hb.trans ?_⟩ <;> norm_num [val,r6,D]

#print axioms alphaR6
end AppendixE.Odds.Intv
