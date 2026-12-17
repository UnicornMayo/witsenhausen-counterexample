import EFitPositive

/-! The exponential remainder with five-term blocks, exact scaling,
and the univariate substitution used by lift(). The centers and
polynomial approximations can be chosen freely. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800

def block (i : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range 5, x^j / ((j+i).factorial:ℝ)

def horner (x : ℝ) :=
  let t := x^4*x
  (((((1/((20:ℕ).factorial:ℝ))*t+block 15 x)*t+block 10 x)*t+block 5 x)*t+block 0 x)

def expense (k : ℝ) := 3*k^21/((21:ℕ).factorial:ℝ)

theorem horner_eq (x : ℝ) :
    horner x = ∑ i ∈ Finset.range 21, x^i / (i.factorial:ℝ) := by
  norm_num [horner,block,Finset.sum_range_succ,Nat.factorial]
  ring

theorem small_exp {x k : ℝ} (hx : |x| ≤ k) (hk : k ≤ 1) :
    Close (exp x) (horner x) (expense k) := by
  rw [Close,horner_eq]
  apply (Real.exp_bound (hx.trans hk) (show 0 < 21 by decide)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 21)
    (by positivity : 0 ≤ ((21:ℕ).succ:ℝ)/((21:ℕ).factorial*21))).trans
  have hp := pow_nonneg ((abs_nonneg x).trans hx) 21
  norm_num [expense,Nat.factorial]
  linarith only [hp]

theorem exp_error {x k p r : ℝ} (hx : |x| ≤ k) (hk : k ≤ 1)
    (hp : Close (horner x) p r) : Close (exp x) p (r+expense k) :=
  by rw [add_comm];exact (small_exp hx hk).trans hp

theorem exp_scale {N : ℕ} (hN : 0 < N) (x c : ℝ) :
    exp x = exp ((x-c)/N)^N*exp c := by
  have hh : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [←exp_nat_mul,←exp_add,mul_div_cancel₀ _ hh.ne',sub_add_cancel]

theorem exp_rule {x c k p q r s : ℝ} {N : ℕ} (hN : 0 < N)
    (hx : |(x-c)/N| ≤ k) (hk : k ≤ 1)
    (hp : Close (horner ((x-c)/N)) p r)
    (h : ∀ u, Close u p (r+expense k) → Close (u^N*exp c) q s) :
    Close (exp x) q s := by
  rw [exp_scale hN x c]
  exact h _ (exp_error hx hk hp)

def mode (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*mode x (n+1)-mode x n

theorem mode_eq {x : ℝ} (hx : x ∈ unit) (n : ℕ) : mode x n = Cheb.T n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [mode]
  | one => rw [mode,Cheb.one hx]
  | more n ih₀ ih₁ =>
    rw [mode,ih₀,ih₁]
    linarith only [Cheb.recurrence hx n]

theorem lift {F : ℝ → ℝ} {m k z r : ℝ} {c : ℕ → ℝ} {N : ℕ}
    (hk : 0 < k) (hz : |z-m| ≤ k)
    (h : ∀ t ∈ unit, Close (F (m+k*t)) (∑ i ∈ Finset.range N, c i*Cheb.T i t) r) :
    Close (F z) (∑ i ∈ Finset.range N, c i*mode ((z-m)/k) i) r := by
  have hw : (z-m)/k ∈ unit := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos hk,div_le_one hk]
    exact hz
  have hm := h _ hw
  rw [mul_div_cancel₀ _ hk.ne',add_sub_cancel] at hm
  simp_rw [mode_eq hw]
  exact hm

#print axioms exp_rule
#print axioms lift
end AppendixE.Fit.Ball
