import EOddsCauchy

/-! The only open hypotheses in this reduction concern the fixed
diagonal D and the coefficients of the two primitives. All masses,
odds, curvature of the atomic overlap, and row choices are derived. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixD.Force
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def actualK (e : Edge) (c : Cuts) := massK e.d (leftMass c) (rightMass c)
def factor (e : Edge) (c : Cuts) (d₀ : ℝ) := sigma d₀ e.d (logRatio c)^2

structure Coeff (e : Edge) (c D : Cuts) (v : Values) (d₀ P Q S A B Y : ℝ) : Prop where
  outer : factor e c d₀ * aCost P S D v ≤ A
  first : factor e c d₀ * bCost Q D v ≤ B
  last : factor e c d₀ * yCost Q D v ≤ Y

structure Coefficients (e : Edge) (c D : Cuts) (v : Values) : Prop where
  one : R₁ e c → Coeff e c D v 5.8 0.2355 0.766996 0.25929 20.02 6.52 5.17
  two : R₂ e c → Coeff e c D v 5.8 0.20502 0.709335 0.24381 15.51 5.66 4.29
  three : R₃ e c → Coeff e c D v 6.1 0.19389 0.759414 0.22813 17.17 6.55 4.43
  four : R₄ e c → Coeff e c D v 6.4 0.22063 0.941818 0.27965 33.57 14.24 7.72
  five : R₅ e c → Coeff e c D v 6.4 0.16101 0.916173 0.21731 20.30 10.45 5.19
  six : R₆ e c → Coeff e c D v 6.75 0.15117 0.937637 0.22561 28.76 15.77 6.16

variable {e : Edge} {c D : Cuts} {v : Values} {d₀ d₁ Z l h a b i j u w P Q S A B Y ρ z : ℝ}

theorem zone_loss (hz : Zone e c d₀ d₁ Z l h a b i j u w)
    (ha : 0 < d₀) (hl : -d₀ ≤ l) (hh : h ≤ d₀)
    (hd : ∀ i, 0 < D i) (hx : Density c P Q S) (hs : Coeff e c D v d₀ P Q S A B Y)
    (hc : Loss.raw d₀ A B Y (logRatio c) ≤ ρ) :
    actualK e c * loss c D v ≤ ρ := by
  have hm := hz.width.left_pos
  have hn := hz.width.right_pos
  have hg := ha.trans_le hz.spacing.1
  have ht : |logRatio c| ≤ e.d := abs_le.mpr
    ⟨by linarith only [hl,hz.ratio.1,hz.spacing.1],by linarith only [hh,hz.ratio.2,hz.spacing.1]⟩
  let r := relative (leftMass c) (rightMass c)
  let s := factor e c d₀
  let K := cap d₀ (logRatio c)
  have hk : 0 < K := cap_pos ha _
  have hσ : 0 ≤ s := sq_nonneg _
  have hnon : 0 ≤ loss c D v :=
    Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (gamma_pos _).le (sq_nonneg _)) (hd i).le
  have hκ : actualK e c ≤ r*(K*s) := massK_scaled hg ha hm hn ht
  have hw := weighted hm hn hd hx v
  change r*loss c D v ≤ _ at hw
  calc
    _ ≤ r*(K*s)*loss c D v := mul_le_mul_of_nonneg_right hκ hnon
    _ = K * (s*(r*loss c D v)) := by ring
    _ ≤ K * (s*charge (aCost P S D v) (bCost Q D v) (yCost Q D v) (logRatio c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hσ) hk.le
    _ ≤ K * charge A B Y (logRatio c) := by
      apply mul_le_mul_of_nonneg_left _ hk.le
      unfold charge s
      linarith only [hs.outer,mul_le_mul_of_nonneg_right hs.first (exp_pos (-logRatio c/2)).le,
        mul_le_mul_of_nonneg_right hs.last (exp_pos (logRatio c/2)).le]
    _ ≤ ρ := hc

theorem cut_loss (he : Physical e) (hc : e.Box c) (hd : ∀ i, 0 < D i)
    (hs : Coefficients e c D v) :
    actualK e c * loss c D v ≤ 0.99 := by
  rcases densities he hc with ⟨h,hx⟩|⟨h,hx⟩|⟨h,hx⟩|⟨h,hx⟩|⟨h,hx⟩|⟨h,hx⟩
  · exact (zone_loss h (by norm_num) (by norm_num) (by norm_num) hd hx
      (hs.one h) (Loss.row1 h.ratio)).trans (by norm_num)
  · exact (zone_loss h (by norm_num) (by norm_num) (by norm_num) hd hx
      (hs.two h) (Loss.row2 h.ratio)).trans (by norm_num)
  · exact (zone_loss h (by norm_num) (by norm_num) (by norm_num) hd hx
      (hs.three h) (Loss.row3 h.ratio)).trans (by norm_num)
  · exact (zone_loss h (by norm_num) (by norm_num) (by norm_num) hd hx
      (hs.four h) (Loss.row4 h.ratio)).trans (by norm_num)
  · exact (zone_loss h (by norm_num) (by norm_num) (by norm_num) hd hx
      (hs.five h) (Loss.row5 h.ratio)).trans (by norm_num)
  exact (zone_loss h (by norm_num) (by norm_num) (by norm_num) hd hx
    (hs.six h) (Loss.row6 h.ratio)).trans (by norm_num)

theorem reserve (he : Physical e) (hc : e.Box c) (hd : ∀ i, 0 < D i)
    (hs : Coefficients e c D (score z v)) (δ : Cuts) :
    (∑ i, (Λ i+0.01*D i)*δ i^2/γ (c i)) ≤
      (∑ i, (Λ i+D i)*δ i^2/γ (c i)) -
      2*actualK e c*(∑ i, base c i*δ i)*(∑ i, correction c z v i*δ i) := by
  have hm : 0 < leftMass c := by
    rw [leftMass_eq]
    exact mul_pos (gamma_pos _) (I_pos (sub_pos.mpr hc.ordered.1) _)
  have hn : 0 < rightMass c := by
    rw [rightMass_eq]
    exact mul_pos (gamma_pos _) (I_pos (sub_pos.mpr hc.ordered.2) _)
  have hk : 0 < actualK e c := massK_pos (by linarith [he.1.within.gap.1]) hm hn
  have hh := cut_loss he hc hd hs
  unfold loss at hh
  rw [←major_eq] at hh
  have hi := Rank.reserve (γ:=fun i => γ (c i)) hk.le hd (fun i => gamma_pos _) hh Λ δ
  rw [show (1:ℝ)-0.99=0.01 by norm_num] at hi
  exact hi

#print axioms cut_loss
#print axioms reserve
end AppendixE.Odds
