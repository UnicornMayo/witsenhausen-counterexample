import ECubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Algebra of the bivariate comparison. At each fixed first argument
all divisions are ordinary Chebyshev divisions in the second argument. -/
noncomputable section
namespace AppendixE.Cheb
open Real Set Finset
set_option maxHeartbeats 1400000

def T (i : ℕ) (y : ℝ) := Real.cos (i*Real.arccos y)
@[simp] theorem zero (y : ℝ) : T 0 y = 1 := by simp [T]
theorem bound (i : ℕ) (y : ℝ) : |T i y| ≤ 1 := Real.abs_cos_le_one _

theorem one {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) : T 1 y = y := by
  simpa [T] using Real.cos_arccos hy.1 hy.2

theorem recurrence {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) (i : ℕ) :
    T (i+2) y + T i y = 2*y*T (i+1) y := by
  let θ := Real.arccos y
  have he : cos θ = y := Real.cos_arccos hy.1 hy.2
  unfold T
  rw [show (↑(i+2:ℕ):ℝ)*Real.arccos y = (↑(i+1:ℕ):ℝ)*θ+θ by push_cast; unfold θ; ring,
    show (↑i:ℝ)*Real.arccos y = (↑(i+1:ℕ):ℝ)*θ-θ by push_cast; unfold θ;ring,
    Real.cos_add,Real.cos_sub,he]
  unfold θ
  ring

theorem product (i j : ℕ) (x : ℝ) :
    2*T i x*T j x = T (i+j) x + T (i-j+(j-i)) x := by
  have h : T (i-j+(j-i)) x = cos ((i:ℝ)*arccos x-(j:ℝ)*arccos x) := by
    rcases Nat.le_total j i with h|h
    · simp only [T,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,sub_mul]
    rw [← Real.cos_neg,neg_sub]
    simp only [T,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_mul]
  rw [h]
  simp only [T,Nat.cast_add,add_mul,cos_add,cos_sub]
  ring

/-- A polynomial of degree at most n+1. -/
def value (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  a 0 + a 1*T 1 y + ∑ i ∈ range n, a (i+2)*T (i+2) y

def quot (b : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  b 0 + ∑ i ∈ range n, b (i+1)*T (i+1) y

structure Division (a b : ℕ → ℝ) (t r : ℝ) (n : ℕ) : Prop where
  result : r = a 0 + t*b 0 - b 1/2
  start : b 0 = a 1 + t*b 1 - b 2/2
  step : ∀ i < n, b (i+1) = 2*a (i+2)+2*t*b (i+2)-b (i+3)
  stop : b (n+1)=0
  stop' : b (n+2)=0

private theorem telescope {a b : ℕ → ℝ} {t r y : ℝ} (hy : y ∈ Set.Icc (-1) 1)
    {n : ℕ} (h : Division a b t r n) (k : ℕ) (hk : k ≤ n) :
    value a k y = r + (y-t)*quot b k y +
      b (k+1)*T k y/2 + b (k+2)*T (k+1) y/2
        - t*b (k+1)*T (k+1) y := by
  induction k with
  | zero =>
    simp only [value,quot,range_zero,sum_empty,zero_add,add_zero,one hy]
    rw [h.result,zero]
    linear_combination -y*h.start
  | succ k ih =>
    have hi := ih (by omega)
    unfold value quot at hi ⊢
    rw [sum_range_succ,sum_range_succ]
    have he := recurrence hy k
    have hs := h.step k hk
    change _ + (_ + a (k+2)*T (k+2) y) = r + (y-t) * (b 0 + ((∑ i ∈ range k, b (i+1)*T (i+1) y) + b (k+1)*T (k+1) y)) + b (k+2)*T (k+1) y/2 + b (k+3)*T (k+2) y/2 - t*b (k+2)*T (k+2) y
    linear_combination hi - T (k+2) y/2 * hs + b (k+1)/2 * he

theorem division {a b : ℕ → ℝ} {t r y : ℝ} {n : ℕ}
    (hy : y ∈ Set.Icc (-1) 1) (h : Division a b t r n) :
    value a n y = r + (y-t)*quot b n y := by
  simpa only [h.stop,h.stop',zero_mul,mul_zero,zero_div,add_zero,sub_zero] using
    telescope hy h n le_rfl
end AppendixE.Cheb
