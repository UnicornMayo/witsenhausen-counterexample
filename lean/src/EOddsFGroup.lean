import EOddsFTransfer
import EOddsFModel

noncomputable section
namespace AppendixE.Odds.Arc
open Real Set MeasureTheory Intv
open Fit.Pair (F₂ F₃ P₂ P₃)
set_option maxHeartbeats 2500000

variable {p : Params} {d₀ d₁ l h : ℝ}

abbrev FChecks (d₀ d₁ l h : ℝ) (p : Params) := FBand d₀ d₁ l h (val p.f) (val p.h)

theorem f_group (P : Fit.Pair) (a : Local) (hf : FChecks d₀ d₁ l h p)
    (hd : a.d ∈ Icc d₀ d₁) (hl : a.L ∈ Icc l h) (hs : a.σ = sigma d₀ a.d a.L)
    (hd' : P.d = a.d) (hl' : P.L = a.L) (hk : 0 < a.K)
    (he : a.K=a.d^2*(∫ y, kernel a.d a.L y)) :
    Hit p.F a.f ∧ Hit p.H a.h := by
  have hh (B : ℝ) (h₁ : 0 ≤ B) (h₂ : B < 1) :
      (0 ≤ a.σ*F₂ P.d (P.center B) B ∧ a.σ*F₂ P.d (P.center B) B ≤ a.d*val p.f) ∧
      0 ≤ a.σ*F₃ P.d (P.center B) B ∧ a.σ*F₃ P.d (P.center B) B ≤ a.d*val p.h := by
    rw [Fit.Pair.center, Fit.Pair.slope, hd',hl']
    exact hf.model hd hl hs ⟨h₁,h₂.le⟩
  have ha := kernel_combo P 0 a.σ 0
    (fun u l h => by simpa only [zero_mul,add_zero,zero_add] using (hh u l h).1.1)
  have hb := kernel_combo P (a.d*val p.f) (-a.σ) 0
    (fun u l h => by linarith only [(hh u l h).1.2])
  have hc := kernel_combo P 0 0 a.σ
    (fun u l h => by simpa only [zero_mul,add_zero,zero_add] using (hh u l h).2.1)
  have hd₂ := kernel_combo P (a.d*val p.h) 0 (-a.σ)
    (fun u l h => by linarith only [(hh u l h).2.2])
  rw [hl',hd'] at ha hb hc hd₂
  have hp := hd' ▸ P.pd
  change 0 < a.d at hp
  change (val 0 ≤ a.f ∧ a.f ≤ val p.f) ∧ val 0 ≤ a.h ∧ a.h ≤ val p.h
  rw [Local.f,Local.h,alpha_joint,beta_joint,show val 0 = 0 by simp [val],
    le_div_iff₀ hk,div_le_iff₀ hk,le_div_iff₀ hk,div_le_iff₀ hk,he]
  exact ⟨⟨by linarith only [mul_nonneg hp.le ha],by linarith only [mul_nonneg hp.le hb]⟩,
    by linarith only [mul_nonneg hp.le hc],by linarith only [mul_nonneg hp.le hd₂]⟩

variable {e : Edge} {c : Cuts} {Z x y i j u v : ℝ}

def pair (he : Physical e) (hc : e.Box c) : Fit.Pair :=
  ⟨leftMass c,rightMass c,e.d,sub_pos.mpr (stateLaw.strict hc.ordered.1),
    sub_pos.mpr (stateLaw.strict hc.ordered.2),he.1.within.gap.1,
    he.1.within.gap.2.trans (by norm_num)⟩

theorem f_left (he : Physical e) (hc : e.Box c) (hz : Zone e c d₀ d₁ Z l h x y i j u v)
    (hf : FChecks d₀ d₁ l h p) :
    Hit p.F (leftSide e c d₀).f ∧ Hit p.H (leftSide e c d₀).h :=
  f_group (pair he hc) _ hf hz.spacing hz.ratio rfl rfl rfl
    (sides_regular he hc (by linarith only [hf.pos] : 0 < d₀)).1.kappa (leftK hc _)

theorem f_right (he : Physical e) (hc : e.Box c) (hz : Zone e c d₀ d₁ Z l h x y i j u v)
    (hf : FChecks d₀ d₁ (-h) (-l) p) :
    Hit p.F (rightSide e c d₀).f ∧ Hit p.H (rightSide e c d₀).h := by
  have hp : 0 < d₀ := by linarith only [hf.pos]
  have hL : (pair he hc).rev.L = -logRatio c := by
    rw [logRatio,←log_inv,inv_div]; rfl
  exact f_group (pair he hc).rev (rightSide e c d₀) hf hz.spacing
    ⟨neg_le_neg hz.ratio.2,neg_le_neg hz.ratio.1⟩
    (sigma_symm (hp.trans_le hz.spacing.1) hp _).symm rfl hL
    (sides_regular he hc hp).2.kappa (rightK hc _)

#print axioms f_left
#print axioms f_right
end AppendixE.Odds.Arc
