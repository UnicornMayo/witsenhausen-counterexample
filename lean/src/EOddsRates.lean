import EOddsCeiling
import EOddsOrient

/-! The ratio between the two masses converts the coefficient of
one oriented group into the reciprocal overlap of the other. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Intv
set_option maxHeartbeats 2600000

variable {p r : Params} {a b : Local} {d₀ d₁ l h : ℝ}

theorem other_rate (ha : a.Regular) (hb : b.Regular)
    (hL : a.L=log (a.m/b.m)) (hκ : a.κ=b.κ) (hσ : a.σ=b.σ) :
    a.rate=0.0025/(b.K/b.σ) := by
  rw [Local.rate,hL,exp_neg,exp_log (div_pos ha.mass hb.mass),Local.K,Local.K,hκ,hσ]
  have h := ha.mass
  have h' := hb.mass
  have hk := hb.overlap
  have hs := hb.scale
  field_simp

theorem Scalar.Caps.rates (hcap : Scalar.Caps d₀ d₁ l h p r)
    (ha : a.Regular) (hs : a.K/a.σ ∈ rangeK d₀ d₁ l h)
    (hL : l ≤ a.L) (hr : b.rate=0.0025/(a.K/a.σ)) :
    Hit p.K₀ (a.K/a.σ) ∧ Hit p.Γ₀ (Price.rate a.L) ∧ Hit r.G₀ b.rate := by
  have hp := div_pos ha.kappa ha.scale
  have hz : val 0 = 0 := by simp [val]
  change (val 0 ≤ _ ∧ _ ≤ val p.K) ∧ (val 0 ≤ _ ∧ _ ≤ val p.Γ) ∧
    (val 0 ≤ b.rate ∧ b.rate ≤ val r.G)
  rw [hz,hr,Price.rate]
  refine ⟨⟨hp.le,hs.2.trans hcap.k⟩,⟨by positivity,le_trans ?_ hcap.gamma⟩,
    by positivity,(div_le_iff₀ hp).mpr (hcap.g.trans (mul_le_mul_of_nonneg_left hs.1 hcap.pos))⟩
  exact div_le_div_of_nonneg_right (add_le_add_right (exp_le_exp.mpr (neg_le_neg hL)) _) (by norm_num)

structure Rates (a : Local) (p : Params) : Prop where
  k : Hit p.K₀ (a.K/a.σ)
  g : Hit p.G₀ a.rate
  gamma : Hit p.Γ₀ (Price.rate a.L)

variable {e : Edge} {c : Cuts} {Z x y i j u v : ℝ}

theorem rates (he : Physical e) (hc : e.Box c) (hz : Zone e c d₀ d₁ Z l h x y i j u v)
    (hd : 5.8 ≤ d₀) (hl : -d₀ ≤ l) (hh : h ≤ d₀)
    (hcap : Scalar.Caps d₀ d₁ l h p r ∧ Scalar.Caps d₀ d₁ (-h) (-l) r p) :
    Rates (leftSide e c d₀) p ∧ Rates (rightSide e c d₀) r := by
  have hs := hz.scales hd hl hh
  obtain ⟨ha,hb⟩ := sides_regular he hc (by linarith only [hd] : 0 < d₀)
  have hm : (rightSide e c d₀).m=rightMass c := reflect_G _ _
  have hL : (leftSide e c d₀).L=log ((leftSide e c d₀).m/(rightSide e c d₀).m) := by
    rw [hm];rfl
  have hR : (rightSide e c d₀).L=log ((rightSide e c d₀).m/(leftSide e c d₀).m) := by
    rw [hm,←inv_div,log_inv];rfl
  have hk : (rightSide e c d₀).K/(rightSide e c d₀).σ ∈ rangeK d₀ d₁ (-h) (-l) := by
    rw [Local.K,hm];exact hs.right
  obtain ⟨hk₁,hg₁,hr₂⟩ := hcap.1.rates ha hs.left hz.ratio.1 (other_rate hb ha hR rfl rfl)
  obtain ⟨hk₂,hg₂,hr₁⟩ := hcap.2.rates hb hk (neg_le_neg hz.ratio.2) (other_rate ha hb hL rfl rfl)
  exact ⟨⟨hk₁,hr₁,hg₁⟩,⟨hk₂,hr₂,hg₂⟩⟩

#print axioms rates
end AppendixE.Odds.Arc
