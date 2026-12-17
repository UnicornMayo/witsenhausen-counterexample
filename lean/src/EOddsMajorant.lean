import EOddsDensity

/-! Convex upper estimates for the two outer density quantities and
their shared-switch counterpart. For the latter use both lower
tangents at the upper endpoint of the range of shared cuts. -/
noncomputable section
namespace AppendixE.Odds
open Real Set
set_option maxHeartbeats 1900000

def joint (b i j x : ℝ) :=
  exp ((x-b)*slope (-b) i)/I (-b) i + exp ((b-x)*slope b j)/I b j
def major (t i v x : ℝ) :=
  exp ((2*x*i-i^2)/25 + 3*(x-t)*slope (-t) i) * I x v

variable {q t a b i j v P Q : ℝ}

theorem share (hab : a < b) (hi : 0 < i) (hj : 0 < j)
    (ha : joint b i j a ≤ Q) (hb : joint b i j b ≤ Q)
    (hq : q ∈ Icc a b) : shared q i j ≤ Q := by
  have hc : ConvexOn ℝ univ (joint b i j) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u w hu hw hs
    have h₁ := convexOn_exp.2 (mem_univ ((x-b)*slope (-b) i)) (mem_univ ((y-b)*slope (-b) i))
      hu hw hs
    have h₂ := convexOn_exp.2 (mem_univ ((b-x)*slope b j)) (mem_univ ((b-y)*slope b j)) hu hw hs
    simp only [smul_eq_mul] at h₁ h₂ ⊢
    rw [show u*((x-b)*slope (-b) i)+w*((y-b)*slope (-b) i) = (u*x+w*y-b)*slope (-b) i by
      linarith only [congrArg (fun t : ℝ => t*b*slope (-b) i) hs]] at h₁
    rw [show u*((b-x)*slope b j)+w*((b-y)*slope b j) = (b-(u*x+w*y))*slope b j by
      linarith only [congrArg (fun t : ℝ => t*b*slope b j) hs]] at h₂
    unfold joint
    apply (add_le_add (div_le_div_of_nonneg_right h₁ (I_pos hi (-b)).le)
      (div_le_div_of_nonneg_right h₂ (I_pos hj b).le)).trans_eq
    ring
  have hh := reciprocal hi (-b) (-q)
  rw [show -b- -q=q-b by ring] at hh
  exact (add_le_add hh (reciprocal hj b q)).trans (endpoints (f:=joint b i j) hc hab hq ha hb)

theorem side (hab : a < b) (hi : 0 < i) (hv : 0 < v)
    (ha : major t i v a ≤ P^2 * I (-t) i ^3)
    (hb : major t i v b ≤ P^2 * I (-t) i ^3)
    (hq : q ∈ Icc a b) : outer q i v ≤ P^2 := by
  have hc : ConvexOn ℝ univ (major t i v) := by
    have he : major t i v = fun x =>
        exp ((2*i/25+3*slope (-t) i)*x + (-(i^2)/25-3*t*slope (-t) i))*I x v := by
      ext x
      unfold major
      congr 2
      ring
    rw [he]
    exact convex hv.le _ _
  have hm := endpoints hc hab hq ha hb
  have ht := tangent hi (-t) (-q)
  rw [show -q- -t = t-q by ring] at ht
  have hp := I_pos hi (-t)
  have hu : exp ((2*q*i-i^2)/25) * I q v =
      major t i v q * exp ((t-q)*slope (-t) i)^3 := by
    unfold major
    rw [mul_right_comm (exp _) (I q v),←exp_nat_mul,←exp_add]
    congr 2
    norm_num
    ring
  rw [outer_eq _ _ hi,div_le_iff₀ (pow_pos (I_pos hi _) _),hu]
  apply (mul_le_mul_of_nonneg_right hm (show 0 ≤ exp ((t-q)*slope (-t) i)^3 by positivity)).trans
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 3) (sq_nonneg _)

theorem sides {m : ℝ} (ha : a < m) (hb : m < b) (hi : 0 < i) (hv : 0 < v)
    (ha₁ : major a i v a ≤ P^2 * I (-a) i ^3)
    (ha₂ : major a i v m ≤ P^2 * I (-a) i ^3)
    (hb₁ : major b i v m ≤ P^2 * I (-b) i ^3)
    (hb₂ : major b i v b ≤ P^2 * I (-b) i ^3)
    (hq : q ∈ Icc a b) : outer q i v ≤ P^2 := by
  rcases _root_.le_total q m with h|h
  · exact side ha hi hv ha₁ ha₂ ⟨hq.1,h⟩
  exact side hb hi hv hb₁ hb₂ ⟨h,hq.2⟩

#print axioms share
#print axioms sides
end AppendixE.Odds
