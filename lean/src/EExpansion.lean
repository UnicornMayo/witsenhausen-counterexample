import EChebyshev

/-! Exactly three polynomial divisions remove the spacing variable from
the remaining sign tests. The bound applies uniformly at every Y,
including the midpoint of the prescribed spacing. -/
noncomputable section
namespace AppendixE.Cheb
open Set Finset
set_option maxHeartbeats 1600000

theorem quotient_succ (b : ℕ → ℝ) (n : ℕ) {y : ℝ} :
    quot b (n+1) y = value b n y := by
  unfold quot value
  rw [sum_range_succ']
  simp only [Nat.zero_add, Nat.add_assoc]
  ring

theorem remainder_bound {b : ℕ → ℝ} {n : ℕ} {r : ℝ} (y : ℝ)
    (h : (∑ i ∈ range n, |b (i+1)|) ≤ r) :
    |quot b n y - b 0| ≤ r := by
  rw [quot,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum fun i _ => ?_) h
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bound _ _)

structure Table (p : ℕ → ℝ) (t w err σ μ : ℝ) (n : ℕ) where
  p₁ : ℕ → ℝ
  p₂ : ℕ → ℝ
  q : ℕ → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  first : Division p p₁ t a (n+2)
  second : Division p₁ p₂ t b (n+1)
  third : Division p₂ q t c n
  spread : (∑ i ∈ range n, |q (i+1)|) ≤ r
  positive : 0 < a-err-σ
  left : Cubic.Test (a-err-σ) (-b) (c-μ*w^2) (-(q 0)) r (1+t)
  right : Cubic.Test (a-err-σ) b (c-μ*w^2) (q 0) r (1-t)

variable {p : ℕ → ℝ} {t w err σ μ : ℝ} {n : ℕ}

theorem sandwich {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) (h : Table p t w err σ μ n) :
    σ + μ*(w*(y-t))^2 < value p (n+2) y - err := by
  have eq := division hy h.first
  rw [quotient_succ _ (n+1),division hy h.second,
    quotient_succ _ n,division hy h.third] at eq
  have hv : -(1+t) ≤ y-t ∧ y-t ≤ 1-t := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hq := remainder_bound y h.spread
  have hp : 0 < h.a-err-σ+h.b*(y-t)+(h.c-μ*w^2)*(y-t)^2+(y-t)^3*quot h.q n y := by
    rcases le_total 0 (y-t) with ht|ht
    · exact Cubic.ray h.positive h.right ht hv.2 (by linarith [(abs_le.mp hq).1])
    have he := Cubic.ray h.positive h.left (h:=-(y-t)) (Q:=-quot h.q n y)
      (by linarith) (by linarith [hv.1]) (by linarith [(abs_le.mp hq).2])
    linarith only [he]
  linarith only [hp,eq]

theorem certify {x Y d Δ : ℝ} (hy : Y ∈ Set.Icc (-1) 1)
    (h : Table p t w err σ μ n) (hs : d-Δ = w*(Y-t))
    (he : |x-value p (n+2) Y| ≤ err) :
    σ+μ*(d-Δ)^2 < x := by
  rw [hs]
  linarith only [sandwich hy h,(abs_le.mp he).1]

#print axioms certify
end AppendixE.Cheb
