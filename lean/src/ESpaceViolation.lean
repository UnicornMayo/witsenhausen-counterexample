import ESpaceGeometry

/-! Only an appended pair can violate the improved spacing. The first
such pair has a definite lower bound on the preceding radius. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixB AppendixD Set
set_option maxHeartbeats 1800000

variable {S g : ℝ → ℝ} {m b p q r s t z w h k d : ℝ}

structure Violation (S g : ℝ → ℝ) (m b p q r z w : ℝ) : Prop where
  left : Exterior S g m p q z
  right : Exterior S g b q r w
  prev : 2.30 ≤ z-p
  link : Link z q w
  step : ∃ s t, Tie g m b q s t ∧ 4.88 < t-s
  short : w-z ≤ 5.80 ∨ 10 ≤ z ∧ w-z ≤ 6.10+0.15*(min z 12-10)

namespace Violation
variable (c : Violation S g m b p q r z w)
include c

theorem gap : 4.90 ≤ w-z ∧ w-z ≤ 6.40 := by
  refine ⟨c.link.spacing.1,?_⟩
  rcases c.short with h|h
  · linarith
  linarith [h.2,min_le_right z 12]

theorem small_upper (h : 5.80 < w-z) :
    10 ≤ z ∧ 12+((w-z)-6.40)/0.15 ≤ z := by
  have hh := c.short.resolve_left h.not_ge
  exact ⟨hh.1, by rw [show (0.15:ℝ) = 3/20 by norm_num]; linarith [hh.2,min_le_left z 12]⟩

theorem distances : (2.16 ≤ q-z ∧ q-z < 3.80) ∧ (1.90 ≤ w-q ∧ w-q < 3.61) := by
  obtain ⟨s,t,ht,_⟩ := c.step
  have hl := c.left.shift
  have hr := c.right.shift
  refine ⟨⟨(exterior_cap c.left).2,?_⟩,c.link.right.1,?_⟩
  · by_contra! hh
    exact shift_cap (sub_nonneg.mpr ht.inside.2.le)
      (ht.fit_right ht.pair.right.low le_rfl).2 (k:=q-z-0.160) (by linarith)
      (by linarith) (x:=3.64) (by norm_num) (by linarith) c.gap.2 (by norm_num)
  by_contra! hh
  exact shift_cap (sub_nonneg.mpr ht.inside.1.le)
    (ht.fit_left ht.pair.left.low le_rfl).2 (k:=w-q-0.035) (by linarith)
    (by linarith) (x:=3.575) (by norm_num) (by linarith) c.gap.2 (by norm_num)

theorem cuts : 3.15 < p ∧ p < 14.70 ∧ 9.70 < q ∧ q < 20.80 ∧
    4.25 ≤ q-p ∧ q-p < 8.20 ∧ 4.25 ≤ r-q ∧ 2.16 ≤ r-w := by
  have h₁ := c.left.radii
  have h₂ := c.left.range
  have h₃ := c.link.mean
  have h₄ := c.prev
  have h₅ := c.distances
  have h₆ := c.left.shift
  exact ⟨by linarith,by linarith,by linarith,by linarith,c.left.length.1,
    by linarith,c.right.length.1,(exterior_cap c.right).2⟩

theorem limits (h : 5.80 < w-z) :
    w-z-1.31 ≤ q-p ∧ max 10 (12+(w-z-6.40)/0.15)+ (w-z)-3.61 ≤ q := by
  have hu := c.distances.2.2
  have ht := max_le (c.small_upper h).1 (c.small_upper h).2
  exact ⟨by linarith [c.prev],by linarith⟩

theorem test (hS : Response S g) {X : ℝ} (hx : w+2.16 ≤ X) :
    S X-X ≤ X-w+0.86 := by
  have hc := hS.best X b
  unfold cost at hc
  have hb := c.right.seg.center.low
  have hh := c.right.shift
  have he : (X-b)^2 ≤ (X-w+0.035)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  by_contra! hf
  have hl : (X-w+0.86)^2 ≤ (S X-X)^2 :=
    pow_le_pow_left₀ (by linarith) hf.le 2
  linarith only [hc,hb,he,hl,hx,risk_nonneg g (S X)]

end Violation

def Exclusion (S g : ℝ → ℝ) :=
  ∀ m b p q r z w, Violation S g m b p q r z w → False

theorem next_pair (hx : Exclusion S g)
    (ha : Exterior S g m p q z) (hb : Exterior S g b q r w) (hp : 2.30 ≤ z-p)
    (hc : Eligible g m b) (ht : Tie g m b q s t) (hj : 4.88 < t-s) (hl : Link z q w) :
    Bounds p q r z w := by
  have hs := fun h => hx m b p q r z w ⟨ha,hb,hp,hl,⟨s,t,ht,hj⟩,h⟩
  exact appended ha hb hc ht hl (lt_of_not_ge (fun h => hs (.inl h)))
    (fun hz => lt_of_not_ge (fun h => hs (.inr ⟨hz,h⟩)))

#print axioms Violation.distances
#print axioms Violation.cuts
#print axioms Violation.test
#print axioms next_pair
end AppendixE.Space
