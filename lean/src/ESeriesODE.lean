import EStateLaw

/-! Finite, a posteriori error control for the Gaussian moment
recursion. An integrating factor proves the power-saving remainder
on the entire unit interval, without an infinite Taylor expansion. -/
noncomputable section
namespace AppendixE.Series
open Real Set MeasureTheory
set_option maxHeartbeats 4300000
set_option maxRecDepth 7800

def prev (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => c n

def poly (c : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), c j*t^j

def expo (a b t : ℝ) := exp (a*t+b*t^2/2)
def rem (a b : ℝ) (c : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ((a+b*t)*c n+b*prev c n)*t^n

structure Rec (a b : ℝ) (c : ℕ → ℝ) (n : ℕ) : Prop where
  init : c 0 = 1
  step : ∀ j < n, ((j:ℝ)+1)*c (j+1) = a*c j+b*prev c j

variable {a b r t : ℝ} {c : ℕ → ℝ} {n : ℕ}

theorem dexpo (a b t : ℝ) : HasDerivAt (expo a b) ((a+b*t)*expo a b t) t := by
  have ht := hasDerivAt_id' t
  refine (((ht.const_mul a).add (((ht.pow 2).const_mul b).div_const 2)).exp).congr_deriv ?_
  unfold expo
  norm_num
  ring

theorem Rec.dpoly (h : Rec a b c n) (t : ℝ) :
    HasDerivAt (poly c n) ((a+b*t)*poly c n t-rem a b c n t) t := by
  induction n with
  | zero =>
    have he : poly c 0 = fun _ => c 0 := by funext x;simp [poly]
    rw [he]
    simpa [rem,prev] using! (hasDerivAt_const t (c 0))
  | succ n ih =>
    have hh : Rec a b c n := ⟨h.init,fun j hj => h.step j (by omega)⟩
    have hp : poly c (n+1) = fun t => poly c n t + c (n+1)*t^(n+1) := by
      funext x
      exact Finset.sum_range_succ _ _
    rw [hp]
    refine ((ih hh).add (((hasDerivAt_id' t).pow (n+1)).const_mul (c (n+1)))).congr_deriv ?_
    simp only [rem,show prev c (n+1)=c n from rfl,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [pow_succ]
    linarith only [congrArg (fun x => x*t^n) (h.step n (by omega))]

theorem Rec.zero (h : Rec a b c n) : poly c n 0 = 1 := by
  rw [poly,Finset.sum_range_succ',h.init]
  simp

def Allow (a b : ℝ) (c : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  (|a|+|b|)*|c n|+|b| *|prev c n| ≤ r*((n:ℝ)+1-|a|-|b|)

theorem major (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (he : Allow a b c n r) :
    |rem a b c n t| ≤ r*((n:ℝ)+1-(a+b*t)*t)*t^n := by
  have h (u : ℝ) : |u*t| ≤ |u| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  have hv := (abs_add_le a (b*t)).trans (add_le_add le_rfl (h b))
  rw [rem,abs_mul,abs_of_nonneg (pow_nonneg ht.1 n)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.1 _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx := (le_abs_self _).trans ((h (a+b*t)).trans hv)
  unfold Allow at he
  linarith only [he,mul_le_mul_of_nonneg_right hv (abs_nonneg (c n)),
    mul_le_mul_of_nonneg_left hx hr]

theorem side (h : Rec a b c n) (hr : 0 ≤ r) (he : Allow a b c n r)
    (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hs : |s| = 1) :
    s*(expo a b t-poly c n t) ≤ r*t^(n+1) := by
  let F (x : ℝ) := (r*x^(n+1)+s*poly c n x)/expo a b x
  let D (x : ℝ) := (r*((n:ℝ)+1-(a+b*x)*x)*x^n-s*rem a b c n x)/expo a b x
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    have hp : 0 < expo a b x := exp_pos _
    refine (((((hasDerivAt_id' x).pow (n+1)).const_mul r).add ((h.dpoly x).const_mul s)).div
      (dexpo a b x) hp.ne').congr_deriv ?_
    simp only [D,Pi.add_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    refine div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans ?_)) (exp_pos _).le
    rw [abs_mul,hs,one_mul]
    exact major (interior_subset hx) hr he
  have hv := hm (show 0 ∈ Icc (0:ℝ) 1 by norm_num) ht ht.1
  have h0 : F 0 = s := by simp [F,h.zero,expo]
  rw [h0] at hv
  unfold F at hv
  linarith only [(le_div_iff₀ (show 0 < expo a b t from exp_pos _)).mp hv]

theorem remainder (h : Rec a b c n) (hr : 0 ≤ r) (he : Allow a b c n r)
    (ht : t ∈ Icc (0:ℝ) 1) : |expo a b t-poly c n t| ≤ r*t^(n+1) := by
  exact abs_le.mpr ⟨by linarith only [side h hr he ht (-1) (by norm_num)],
    by linarith only [side h hr he ht 1 (by norm_num)]⟩

#print axioms remainder
end AppendixE.Series
