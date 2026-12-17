import EHCInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Fixed-point division, a clipped reciprocal with positive inputs,
and bounded sums. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

namespace R
def z (n : ℕ) := point ((n:ℤ)*D)
def div (a : R) (n : ℕ) : R := ⟨a.lo/n,-(-a.hi/n)⟩
def inv (a : R) : R := ⟨D*D / max D a.hi,-(-(D*D) / max D a.lo)⟩
def widen (a b : R) : R := ⟨a.lo-b.hi,a.hi+b.hi⟩
def pow (a : R) : ℕ → R
  | 0 => z 1
  | n+1 => pow a n*a
def sum (f : ℕ → R) : ℕ → R
  | 0 => z 0
  | n+1 => sum f n + f n
end R

noncomputable section
variable {a b : R} {x y : ℝ} {n : ℕ} {i j : ℤ}

theorem D_pos : (0:ℤ) < D := by decide
theorem D_real : (0:ℝ) < D := by exact_mod_cast D_pos
theorem val_D : val D = 1 := div_self D_real.ne'
theorem val_mul (i : ℤ) : val (i*D) = (i:ℝ) := by
  unfold val
  rw [Int.cast_mul,mul_div_cancel_right₀ _ D_real.ne']

theorem point (i : ℤ) : Hit (R.point i) (val i) := ⟨le_rfl,le_rfl⟩
theorem whole (n : ℕ) : Hit (R.z n) (n:ℝ) := by
  simpa only [val_mul,Int.cast_natCast,R.z] using point ((n:ℤ)*D)
theorem zero : Hit (R.z 0) 0 := by simpa using whole 0
theorem one : Hit (R.z 1) 1 := by simpa using whole 1

theorem downDiv (i : ℤ) (hj : 0 < j) : val (i/j) ≤ val i / (j:ℝ) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  rw [le_div_iff₀ hp,val,val,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.ediv_mul_le i hj.ne') D_real.le

theorem upDiv (i : ℤ) (hj : 0 < j) : val i / (j:ℝ) ≤ val (-(-i/j)) := by
  simpa only [val,Int.cast_neg,neg_div,neg_neg] using neg_le_neg (downDiv (-i) hj)

theorem Hit.div (h : Hit a x) (hn : 0 < n) : Hit (a.div n) (x/(n:ℝ)) := by
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have h₁ := downDiv a.lo hn'
  have h₂ := upDiv a.hi hn'
  rw [Int.cast_natCast] at h₁ h₂
  exact ⟨h₁.trans (div_le_div_of_nonneg_right h.1 (by positivity)),
    (div_le_div_of_nonneg_right h.2 (by positivity)).trans h₂⟩

theorem Hit.inv (h : Hit a x) (hx : 1 ≤ x) : Hit a.inv (1/x) := by
  have hg (i : ℤ) : 0 < max D i := lt_of_lt_of_le D_pos (le_max_left _ _)
  have hv (i : ℤ) : 0 < val (max D i) := by
    rw [val];exact div_pos (by exact_mod_cast hg i) D_real
  have he (i : ℤ) : val (D*D)/(max D i:ℤ) = 1/val (max D i) := by
    rw [val_mul,val,one_div,inv_div]
  have h₀ := downDiv (D*D) (hg a.hi)
  have h₁ := upDiv (D*D) (hg a.lo)
  rw [he] at h₀ h₁
  have hm : val (max D a.lo) ≤ x := by
    rcases max_choice D a.lo with hh|hh
    · rw [hh,val_D];exact hx
    rw [hh];exact h.1
  exact ⟨h₀.trans (one_div_le_one_div_of_le (by linarith)
    (h.2.trans (val_le (le_max_right _ _)))),
    (one_div_le_one_div_of_le (hv _) hm).trans h₁⟩

theorem Hit.widen (h : Hit a x) (hr : Hit b y) {v : ℝ} (hv : |v-x| ≤ y) :
    Hit (a.widen b) v := by
  change val (a.lo-b.hi) ≤ v ∧ v ≤ val (a.hi+b.hi)
  have he := abs_le.mp hv
  rw [show val (a.lo-b.hi)=val a.lo-val b.hi by simp [val,sub_div],
    show val (a.hi+b.hi)=val a.hi+val b.hi by simp [val,add_div]]
  constructor <;> linarith only [h.1,h.2,hr.2,he.1,he.2]

theorem Hit.pow (h : Hit a x) (n : ℕ) : Hit (a.pow n) (x^n) := by
  induction n with
  | zero => rw [R.pow,pow_zero];exact one
  | succ n ih => rw [R.pow,pow_succ];exact ih.mul h

theorem Hit.sum {f : ℕ → R} {g : ℕ → ℝ} (n : ℕ) (hf : ∀ i < n, Hit (f i) (g i)) :
    Hit (R.sum f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simp only [R.sum,Finset.range_zero,Finset.sum_empty];exact zero
  | succ n ih =>
    rw [R.sum,Finset.sum_range_succ]
    exact (ih (fun i hi => hf i (by omega))).add (hf n (by omega))

#print axioms Hit.inv
#print axioms Hit.sum
end
end AppendixE.Series.Numeric
