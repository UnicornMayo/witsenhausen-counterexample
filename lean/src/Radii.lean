import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The geometric consequences of two short traces. The switch inequality
below comes from the two test actions and the movement lower bound.
All comparisons are made before taking a square root. -/
namespace Radii
noncomputable section

theorem bracket {t : ℝ} (lo : 1/5 ≤ t) (hi : t ≤ 59/100) :
    0 < t-18/100-(t+1/5)*t^2 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
    (show 0 ≤ t+99/100 by linarith)
  linarith

theorem movement {t h E : ℝ} (hh : 0 ≤ h) (ht : |t| ≤ 59/100)
    (tr : t^2-(t^2)^2 ≤ E) :
    384/10000*(min h (19/4))^2 ≤ E+1/25*(h-t)^2 := by
  have red : (min h (19/4)-|t|)^2 ≤ (h-t)^2 := by
    have t₀ : 0 ≤ |t| := abs_nonneg t
    have cmp : (h-|t|)^2 ≤ (h-t)^2 := by
      nlinarith [sq_abs t, mul_le_mul_of_nonneg_left (le_abs_self t) hh]
    refine le_trans ?_ cmp
    rcases le_total h (19/4) with h₁ | h₁
    · rw [min_eq_left h₁]
    · rw [min_eq_right h₁]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  set a := |t|
  rw [← sq_abs t] at tr
  set H := min h (19/4)
  have H₁ : H ≤ 19/4 := min_le_right _ _
  have hc : 0 ≤ (a-H/25)^2+a^2*(1/25-a^2) := by
    rcases le_total a (1/5) with h|h
    · have a₀ : 0 ≤ a := abs_nonneg t
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by nlinarith))
    · have hs : (a-19/100)^2 ≤ (a-H/25)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have b := mul_nonneg (sub_nonneg.mpr h) (bracket h ht).le
      linarith only [hs,b]
  change a^2-(a^2)^2 ≤ E at tr
  linarith only [red,tr,hc]

/-- If a test center has distance h and cost P, a trace on the other side
at distance k costs at least 0.0384 k² in movement and estimation. -/
def fits (P h k : ℝ) := 384/10000*k^2 ≤ P + h^2/25

theorem cap {h k P : ℝ} (hh : 0 ≤ h) (hD : h+k ≤ 806/100)
    (hc : P ≤ 17/100) (f : fits P h (min k (19/4))) : k < 19/4 := by
  by_contra! hk
  rw [min_eq_right hk] at f
  unfold fits at f
  linarith [pow_le_pow_left₀ hh (show h ≤ 331/100 by linarith) 2]

theorem threshold {P h k T m : ℝ} (hh : 0 ≤ h) (hD : m ≤ h+k)
    (f : fits P h k) (ht : T ≤ m)
    (gap : P+T^2/25 < 384/10000*(m-T)^2) : T < h := by
  by_contra! h'
  have h₁ := pow_le_pow_left₀ hh h' 2
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr ht) (show m-T ≤ k by linarith) 2
  unfold fits at f
  linarith

theorem ceiling {P h k T m : ℝ} (hh : 0 ≤ h) (hD : h+k ≤ m)
    (f : fits P h k) (ht : 0 ≤ T)
    (gap : P+(m-T)^2/25 < 384/10000*T^2) : k < T := by
  by_contra! h'
  have h₁ := pow_le_pow_left₀ hh (show h ≤ m-T by linarith) 2
  have h₂ := pow_le_pow_left₀ ht h' 2
  unfold fits at f
  linarith

theorem corners {h k : ℝ} (hh : 0 ≤ h)
    (f : fits (17/100) h k) (lo : 51/10 ≤ h+k) (hi : h+k ≤ 806/100) :
    208/100 < h ∧ k < 435/100 :=
  ⟨threshold hh lo f (by norm_num) (by norm_num),
   ceiling hh hi f (by norm_num) (by norm_num)⟩

theorem central {h k : ℝ} (hh : 0 ≤ h)
    (f : fits (17/100) h k) (lo : 57/10 ≤ h+k) (hi : h+k ≤ 77/10) :
    238/100 < h ∧ k < 419/100 :=
  ⟨threshold hh lo f (by norm_num) (by norm_num),
   ceiling hh hi f (by norm_num) (by norm_num)⟩

theorem first {h k : ℝ} (hh : 0 ≤ h) (lo : 602/100 ≤ h+k)
    (f : fits (17/100) h k) : 254/100 < h :=
  threshold hh lo f (by norm_num) (by norm_num)

theorem earlier {h k : ℝ} (hh : 0 ≤ h) (lo : 602/100 ≤ h+k)
    (f : fits (11/100) h k) : 270/100 < h :=
  threshold hh lo f (by norm_num) (by norm_num)

theorem jump {h k a b : ℝ} (hh : 0 ≤ h) (lo : 57/10 ≤ h+k)
    (f : fits (11/100) h k) (ha : a ≤ 98/1000*h) (hb : b ≤ 132/1000*k) :
    503/100 < h+k-a-b := by
  have h₁ : 44/100*(h+k) < h := by
    refine threshold hh (le_refl _) f (by linarith) ?_
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 57/10) lo 2]
  linarith

/-- A gap between centers does not directly bound the gap between means.
Keep the inward and outward bounds separately. -/
theorem means {y n z Z q : ℝ} (lo : 51/10 < n-y) (hi : n-y ≤ 806/100)
    (z₀ : -16/100 < z-y) (z₁ : z-y < 35/1000)
    (Z₀ : -16/100 < Z-n) (Z₁ : Z-n < 35/1000)
    (a : 22/10 < q-y) (b : q-y ≤ 44/10)
    (c : 208/100 < n-q) (d : n-q < 435/100) :
    4905/1000 < Z-z ∧ Z-z < 8255/1000 ∧
    19/10 < q-z ∧ q-z < 481/100 ∧ 19/10 < Z-q ∧ Z-q < 481/100 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A posterior with a cheap omitted action carries the cost of reaching
the next uncovered center, even if the source is already beyond it.
The argument only uses the capped movement law, the center comparator
and the end of the retained interval. -/
theorem failed {j y z X W : ℝ} (next : y+806/100 < j)
    (mean : z-y < 35/1000) (endpt : y ≤ X) (hw : 0 ≤ W)
    (trial : W^2 ≤ 425/100+(X-y)^2)
    (movement : 96/100*(min (max 0 (j-X)) (44/10))^2 ≤ W^2) :
    (max 0 (793/100-(X-z)))^2 ≤ W^2 := by
  apply pow_le_pow_left₀ (le_max_left ..) _ 2
  apply max_le hw
  by_cases h : j-X ≤ 44/10
  · rcases le_total (j-X) 0 with a | a
    · linarith
    rw [max_eq_right a,min_eq_left h] at movement
    have lower : 979/1000*(j-X) ≤ W := by
      nlinarith [sq_nonneg (j-X)]
    linarith
  · rw [min_eq_right (le_trans (le_of_not_ge h) (le_max_right 0 _))] at movement
    have low : 431/100 ≤ W := by nlinarith
    have gap : 37/10 ≤ X-y := by nlinarith
    linarith

/-- Two extra centers suffice on a side. -/
theorem stop {x y z v : ℝ} (hx : 75/10 < x) (hy : 51/10 < y-x)
    (hz : 51/10 < z-y) (hv : -16/100 < v-z) : 17 < v := by
  linarith

theorem propagated {y n z : ℝ} (h : z < 17) (hz : -16/100 < z-y)
    (spacing : n-y ≤ 806/100) : n < 2522/100 := by
  linarith


end
end Radii
