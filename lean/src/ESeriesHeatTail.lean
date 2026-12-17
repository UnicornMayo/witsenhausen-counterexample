import ESeriesHeatRec

/-! A two-step majorant. Its linear potential gives the full geometric
tail with no loss when either coefficient vanishes. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {a b A₀ B₀ u w : ℝ} {n k : ℕ}

def cost (a b : ℝ) (k i : ℕ) := |P a b i| *μ (i+k)
def U (A₀ : ℝ) (n k : ℕ) := A₀*√((n:ℝ)+1+k)/(n+1:ℝ)
def W (B₀ : ℝ) (n k : ℕ) := B₀*max ((n:ℝ)+1) ((n:ℝ)+k)/(n+1:ℝ)
def wait (u w s t : ℝ) := ((u+w)*t+w*s)/(1-u-w)

theorem cost_nn (a b : ℝ) (k i : ℕ) : 0 ≤ cost a b k i :=
  mul_nonneg (abs_nonneg _) (mu_nn _)

theorem bound₁ {x y k : ℝ} (hx : 0 < x) (hy : x ≤ y) (hk : 0 ≤ k) :
    √(y+k)*x ≤ √(x+k)*y := by
  have hy' := hx.trans_le hy
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ x*y+k*(x+y) by positivity)]

theorem bound₂ {x y k : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    (y-1+k)*x ≤ max x (x-1+k)*y := by
  have hy' := hx.trans_le hy
  rcases le_total 1 k with hk|hk
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hy'.le)
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hk)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hy'.le)
  linarith only [mul_nonneg hx.le (sub_nonneg.mpr hk)]

theorem weighted (ha : |a| ≤ A₀) (hb : |b| ≤ B₀) (n k i : ℕ) (hi : n ≤ i+1) :
    cost a b k (i+2) ≤ U A₀ n k * cost a b k (i+1) + W B₀ n k * cost a b k i := by
  have hp := (abs_nonneg a).trans ha
  have hq := (abs_nonneg b).trans hb
  have hl : (n:ℝ)+1 ≤ (i:ℝ)+2 := by exact_mod_cast (show n+1 ≤ i+2 by omega)
  have h₁ : A₀*√((i:ℝ)+2+k)/(i+2:ℝ) ≤ U A₀ n k := by
    rw [U,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound₁ (by positivity) hl (by positivity)) hp
  have h₂ : B₀*((i:ℝ)+1+k)/(i+2:ℝ) ≤ W B₀ n k := by
    rw [W,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    simpa only [show (n:ℝ)+1-1=(n:ℝ) by ring,show (i:ℝ)+2-1=(i:ℝ)+1 by ring]
      using bound₂ (k:=(k:ℝ)) (by positivity) hl
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h₁ (cost_nn _ _ _ (i+1)))
    (mul_le_mul_of_nonneg_right h₂ (cost_nn _ _ _ i)))
  have hₐ := abs_add_le (a*P a b (i+1)) (b*P a b i)
  rw [abs_mul,abs_mul] at hₐ
  have ht := hₐ.trans (add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  have hs := mu_ratio (i+1+k)
  rw [show i+1+k+1=i+2+k by omega] at hs
  push_cast at hs
  rw [show (i:ℝ)+1+k+1=(i:ℝ)+2+k by ring] at hs
  have he : μ (i+2+k) = ((i:ℝ)+1+k)*μ (i+k) := by
    rw [show i+2+k=i+k+2 by omega,mu_step]
    push_cast;ring
  unfold cost
  rw [P,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+2)]
  have hd := mul_le_mul_of_nonneg_right ht (mu_nn (i+2+k))
  have hd' := mul_le_mul_of_nonneg_left hs
    (mul_nonneg hp (abs_nonneg (P a b (i+1))))
  field_simp
  linarith only [hd,hd',congrArg (fun t => B₀*|P a b i| *t) he]

#print axioms weighted
end AppendixE.Series.Thermal
