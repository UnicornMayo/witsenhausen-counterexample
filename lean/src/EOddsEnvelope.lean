import EOddsDecay
import EOddsCost

/-! Both oriented overlap envelopes on every physical odds rectangle.
The positive scale σ is common to both orientations. -/
noncomputable section
namespace AppendixE.Odds
open Real Set
set_option maxHeartbeats 2200000
variable {d d₀ d₁ L l h K : ℝ}

def rangeK (d₀ d₁ l h : ℝ) :=
  Icc ((1-1/d₀^2)*√(scaledK d₀ h*scaledK d₁ h)) (scaledK d₀ l)

theorem envelope (ha : 5.8 ≤ d₀) (hd : d ∈ Icc d₀ d₁) (hr : L ∈ Icc l h)
    (hl : -d₀ ≤ l) (hh : h ≤ d₀)
    (hk : (1-1/d^2)*scaledK d L ≤ K ∧ K ≤ scaledK d L) :
    K/sigma d₀ d L ∈ rangeK d₀ d₁ l h := by
  have hp : 0 < d₀ := by linarith
  have hq := hp.trans_le hd.1
  have ht : |L| ≤ d₀ := abs_le.mpr ⟨hl.trans hr.1,hr.2.trans hh⟩
  have hx := scaledK_pos hp L
  have hy := scaledK_pos hq L
  have hs := sigma_pos hq hp L
  have he : scaledK d L/sigma d₀ d L = scaledK d₀ L*sigma d₀ d L := by
    rw [div_eq_iff hs.ne',mul_assoc,←sq,sigma,sq_sqrt (by positivity)]
    field_simp
  constructor
  · have h₁ := scaledK_log ha ((abs_le.mp ht).1) hr.2
    have h₂ := (scaledK_log (ha.trans (hd.1.trans hd.2))
      ((neg_le_neg (hd.1.trans hd.2)).trans (abs_le.mp ht).1) hr.2).trans
      (scaledK_anti (ha.trans hd.1) hd.2 (ht.trans hd.1))
    have ht' : √(scaledK d₀ h*scaledK d₁ h) ≤ scaledK d₀ L*sigma d₀ d L := by
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,sigma,sq_sqrt (by positivity)]
      refine (mul_le_mul h₁ h₂ (scaledK_pos (hq.trans_le hd.2) h).le hx.le).trans_eq ?_
      field_simp
    have h₃ : 0 ≤ 1-1/d₀^2 := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      nlinarith
    have h₄ : 1-1/d₀^2 ≤ 1-1/d^2 := sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hd.1 2)) _
    refine le_trans ?_ (div_le_div_of_nonneg_right hk.1 hs.le)
    rw [mul_div_assoc,he]
    exact mul_le_mul h₄ ht' (sqrt_nonneg _) (h₃.trans h₄)
  · apply (div_le_div_of_nonneg_right hk.2 hs.le).trans
    rw [he]
    exact (mul_le_of_le_one_right hx.le (sigma_le ha hd.1 ht)).trans
      (scaledK_log ha hl hr.1)

variable {e : Edge} {c : Cuts} {Z a b i j u v : ℝ}

structure Scales (e : Edge) (c : Cuts) (d₀ d₁ l h : ℝ) : Prop where
  pos : 0 < sigma d₀ e.d (logRatio c)
  factor_le : factor e c d₀ ≤ (d₀/e.d)^6
  unit : sigma d₀ e.d (logRatio c) ≤ 1
  left : (actualK e c/leftMass c)/sigma d₀ e.d (logRatio c) ∈ rangeK d₀ d₁ l h
  right : (actualK e c/rightMass c)/sigma d₀ e.d (logRatio c) ∈ rangeK d₀ d₁ (-h) (-l)

theorem Zone.scales (hz : Zone e c d₀ d₁ Z l h a b i j u v)
    (ha : 5.8 ≤ d₀) (hl : -d₀ ≤ l) (hh : h ≤ d₀) :
    Scales e c d₀ d₁ l h := by
  have hp : 0 < d₀ := by linarith
  have hq := hp.trans_le hz.spacing.1
  have ht : |logRatio c| ≤ d₀ := abs_le.mpr ⟨hl.trans hz.ratio.1,hz.ratio.2.trans hh⟩
  have hs := oriented hq hz.width.left_pos hz.width.right_pos (ht.trans hz.spacing.1)
  refine ⟨sigma_pos hq hp _,sigma_six ha hz.spacing.1 ht,sigma_le ha hz.spacing.1 ht,
    envelope ha hz.spacing hz.ratio hl hh hs.1,?_⟩
  rw [←sigma_symm hq hp]
  exact envelope ha hz.spacing ⟨neg_le_neg hz.ratio.2,neg_le_neg hz.ratio.1⟩
    (neg_le_neg hh) (by linarith) hs.2

#print axioms Zone.scales
end AppendixE.Odds
