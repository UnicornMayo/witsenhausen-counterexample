import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! D.3. The two scalar comparisons after the Gaussian posterior estimate.
The first uses the variance bound directly. Both proofs use exact
polynomial chords. -/
namespace Slope
noncomputable section

/-- The conditional cost of replacing an isolated posterior by one action
on the right. X is the transformed observation. -/
theorem replacement {m u W X k y : ℝ} (hw : 0 ≤ W) (hm' : m ≤ W)
    (hv : u ≤ W^2/4) (hk : 2*W ≤ k) (hy : k ≤ y) :
    u + m^2 - X*m - y*(y-X) ≤
    max 0 ((k+max 0 (-m))*X - k^2 + W^2/4 + (max 0 (-m))^2) +
      (max 0 (X/2-k))^2 := by
  have hc : k*(k-X)-y*(y-X) ≤ (max 0 (X/2-k))^2 := by
    rcases le_total (X/2-k) 0 with h|h
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+k-X by linarith)]
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (y-X/2)]
  rcases le_total m 0 with h|h
  · rw [max_eq_right (neg_nonneg.mpr h)]
    apply le_trans _ (add_le_add (le_max_right _ _) (le_refl _))
    linarith
  rcases le_total m X with hX|hX
  · rw [max_eq_left (neg_nonpos.mpr h)]
    apply le_trans _ (add_le_add (le_max_right _ _) (le_refl _))
    linarith [mul_nonneg h (sub_nonneg.mpr hX)]
  · apply le_trans _ (add_nonneg (le_max_left _ _) (sq_nonneg _))
    have h1 := mul_nonneg (show 0 ≤ y-m-W by linarith) (show 0 ≤ y+m-X by linarith)
    have h2 := mul_nonneg hw (show 0 ≤ y+m-X-2*W by linarith)
    nlinarith [sq_nonneg W]

/-- Subtracting the quadratic payment from a chord costs at most
its intercept plus one fifth of the squared slope. -/
theorem chord_cost {d h a L R A B v z : ℝ} (hl : L ≤ d) (hr : d ≤ R) (h0 : L < R)
    (left : A ≤ a+h*L) (right : B ≤ a+h*R)
    (conv : (R-L)*v ≤ (R-d)*A + (d-L)*B) (cap : a+h^2/5 ≤ z) :
    v - 5/4*d^2 ≤ z := by
  have he : v ≤ a+h*d := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h0)
    linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hl)]
  nlinarith [sq_nonneg (5*d-2*h)]

def W : ℝ := 29/25
def D (b : ℝ) := b+2*b/(b^2+1/4)
def T (k d : ℝ) := k-d-W^2/(4*(k+d))

theorem increasing : Monotone D := by
  intro x y h
  have he := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (x*y-3/4)^2+(y-x)^2/4 by positivity)
  have hx : 0 < x^2+1/4 := by positivity
  have hy : 0 < y^2+1/4 := by positivity
  have gx : 2*x/(x^2+1/4)*(x^2+1/4) = 2*x := div_mul_cancel₀ _ hx.ne'
  have gy : 2*y/(y^2+1/4)*(y^2+1/4) = 2*y := div_mul_cancel₀ _ hy.ne'
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  unfold D
  linarith only [he,congrArg (fun q : ℝ => q*(y^2+1/4)) gx,
    congrArg (fun q : ℝ => q*(x^2+1/4)) gy]

/-- Input from the Gaussian tail integral. The last six parameters
are two lower bounds on tail probabilities and four density estimates. -/
structure Inputs (J : ℝ → ℝ → ℝ) (f Q : ℝ → ℝ) : Prop where
  conv (k l d r : ℝ) : 0 ≤ l → l ≤ d → d ≤ r → r ≤ W → 2*W < k →
    (r-l)*J k d ≤ (r-d)*J k l + (d-l)*J k r
  tail (k d b : ℝ) : 2*W < k → 0 ≤ d → d ≤ W → 0 ≤ b → D b ≤ T k d →
    J k d ≤ (k+d)*((b^2+17/4-b*D b)*f b - 5/4*D b*Q b)
  half : 1/2-2/5*(2/5) ≤ Q (2/5)
  mills (b : ℝ) : 0 < b → b*f b/(1+b^2) ≤ Q b
  density0 : f (2/5) ≤ (2/5)/(1+(2/5)^2/2)
  density1 : f (23/10) ≤ 3/100
  density2 : f (14/5) ≤ 1/125
  density3 : f 4 ≤ 1/6250

theorem knots {J : ℝ → ℝ → ℝ} {f Q : ℝ → ℝ} (h : Inputs J f Q) :
    J (18/5) 0 ≤ 27/1000 ∧ J (18/5) (19/50) ≤ 11/100 ∧ J (18/5) W ≤ 137/100 ∧
    J (19/4) 0 ≤ 1/1000 ∧ J (19/4) W ≤ 1/20 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_trans (h.tail _ _ (14/5) (by norm_num [W]) (by norm_num)
      (by norm_num [W]) (by norm_num) (by norm_num [W,D,T]))
    unfold D
    have hh := h.mills (14/5) (by norm_num)
    norm_num at hh ⊢
    linarith only [h.density2,hh]
  · apply le_trans (h.tail _ _ (23/10) (by norm_num [W]) (by norm_num)
      (by norm_num [W]) (by norm_num) (by norm_num [W,D,T]))
    unfold D
    have hh := h.mills (23/10) (by norm_num)
    norm_num at hh ⊢
    linarith only [h.density1,hh]
  · apply le_trans (h.tail _ _ (2/5) (by norm_num [W]) (by norm_num [W])
      (le_refl _) (by norm_num) (by norm_num [W,D,T]))
    unfold D W
    linarith only [h.density0,h.half]
  · apply le_trans (h.tail _ _ 4 (by norm_num [W]) (by norm_num)
      (by norm_num [W]) (by norm_num) (by norm_num [W,D,T]))
    unfold D
    have hh := h.mills 4 (by norm_num)
    norm_num at hh ⊢
    linarith only [h.density3,hh]
  · apply le_trans (h.tail _ _ (14/5) (by norm_num [W]) (by norm_num [W])
      (le_refl _) (by norm_num) (by norm_num [W,D,T]))
    unfold D W
    have hh := h.mills (14/5) (by norm_num)
    norm_num at hh ⊢
    linarith only [h.density2,hh]

theorem gap_cost {J : ℝ → ℝ → ℝ} {f Q : ℝ → ℝ} (h : Inputs J f Q)
    {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ W) :
    J (18/5) d - 5/4*d^2 ≤ 37/1000 ∧ J (19/4) d - 5/4*d^2 ≤ 2/1000 := by
  obtain ⟨a,b,c,e,g⟩ := knots h
  constructor
  · rcases le_total d (19/50) with hd|hd
    · apply chord_cost (h := 83/380) (a := 27/1000) hl hd (by norm_num)
        _ _ (h.conv (18/5) _ _ _ (by norm_num) hl hd (by norm_num [W]) (by norm_num [W]))
        (by norm_num)
      · linarith
      · linarith
    · apply chord_cost (h := 21/13) (a := 11/100-21/13*19/50) hd hu (by norm_num [W])
        _ _ (h.conv (18/5) _ _ _ (by norm_num) hd hu (le_refl _) (by norm_num [W]))
        (by norm_num)
      · linarith
      · unfold W at *
        linarith
  · apply chord_cost (h := 49/1160) (a := 1/1000) hl hu (by norm_num [W])
      _ _ (h.conv (19/4) _ _ _ (by norm_num) hl hu (le_refl _) (by norm_num [W]))
      (by norm_num)
    · linarith
    · unfold W at *
      linarith

/-- The diameter and curvature inequalities give the first slope bound. -/
theorem coarse {p n : ℝ}
    (hdiam : 4*(n+n^2) ≤ ((219/25)*min p (33/250))^2)
    (hcurv : p*(51/25 - 3/8 - 4*n) ≤ 2/25) :
    p < 3/50 := by
  by_contra! hp
  let r := min p (33/250)
  have hl : 3/50 ≤ r := le_min hp (by norm_num)
  have hu : r ≤ 33/250 := min_le_right _ _
  have hr : 0 ≤ r := by linarith
  have he : r*(51/25-3/8-4*n) ≤ 2/25 := by
    rcases le_total (51/25-3/8-4*n) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr h).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h).trans hcurv
  -- Bound 4n by 11r − .394 on this interval by squaring at the endpoints.
  have box := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  let z := 11*r-197/500
  have bnd : 4*n ≤ z := by
    have hz : 0 ≤ z := by unfold z; linarith
    have hq : 4*((219/25)*r)^2 ≤ z*(z+4) := by
      unfold z
      linarith
    change 4*(n+n^2) ≤ ((219/25)*r)^2 at hdiam
    by_contra! bad
    linarith [mul_pos (sub_pos.mpr bad) (show 0 < 4*n+z+4 by linarith)]
  have hh := mul_le_mul_of_nonneg_left bnd hr
  unfold z at hh
  linarith

/-- Concavity of a cubic with nonpositive leading coefficients
    on a nonnegative interval, in a form that preserves strictness. -/
theorem chord (c d : ℝ) {b l r x : ℝ} (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hlt : l < r) (hx : l ≤ x) (hy : x ≤ r)
    (h0 : 0 < c + d*l - b*l^2 - 35*l^3)
    (h1 : 0 < c + d*r - b*r^2 - 35*r^3) :
    0 < c + d*x - b*x^2 - 35*x^3 := by
  have h2 : 0 < (r-x)*(c + d*l - b*l^2 - 35*l^3) +
                (x-l)*(c + d*r - b*r^2 - 35*r^3) := by
    rcases hy.eq_or_lt with he|he
    · rw [he]
      linarith [mul_pos (sub_pos.mpr hlt) h1]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) h0)
        (mul_nonneg (sub_nonneg.mpr hx) h1.le)
  have h3 := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    (show 0 ≤ b+35*(x+l+r) by linarith)
  have h4 := mul_nonneg (sub_nonneg.mpr hlt.le) h3
  exact pos_of_mul_pos_right
    (show 0 < (r-l)*(c + d*x - b*x^2 - 35*x^3) by linarith)
    (sub_nonneg.mpr hlt.le)

/-- The second comparison on the remaining triangle. -/
theorem fine {P p : ℝ} (hl : 0 ≤ P) (hu : P ≤ 17/100)
    (hp : p ≤ 3/50) (hk : p*(51/25 - p - 35*p^2 - 5/4*P) ≤ 2/25) :
    p < (31/25+P)/30 := by
  by_contra! hh
  have lp : 31/750 ≤ p := by linarith
  rcases le_total p (47/1000) with h|h
  · have hc := chord (-2/25) (359/100) (b:=77/2) (by norm_num)
      (by norm_num) (by norm_num) lp h (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ p by linarith)]
  · have hc := chord (-2/25) (731/400) (b:=1) (by norm_num)
      (by norm_num) (by norm_num) h hp (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ p by linarith)]

end
end Slope
