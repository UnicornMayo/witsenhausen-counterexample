import FPost

/-! Posterior variances, a sharp range bound and differentiation of the
mixture without any choice of coordinates on the probability simplex. -/
noncomputable section
namespace AppendixF.Post
open MeasureTheory AppendixA
set_option maxHeartbeats 1900000
variable {ι : Type*} [Fintype ι] (m s : ι → ℝ)

theorem T_sum (f : ι → ℝ → ℝ) (y : ℝ) :
    T m s f y = ∑ i, πw m s i y * f i y := by
  rw [T,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [πw,div_mul_eq_mul_div]

omit [Fintype ι] in
theorem dw (i : ι) (y : ℝ) :
    HasDerivAt (fun x => m i * phi (x - s i))
      (-(y-s i)*(m i * phi (y-s i))) y :=
  (((Free.dphi _).comp y ((hasDerivAt_id' y).sub_const (s i))).const_mul (m i)).congr_deriv
    (by ring)

variable [Nonempty ι] (hm : ∀ i, 0 < m i)
include hm

theorem T_mul (f : ι → ℝ → ℝ) (y : ℝ) :
    p m s y * T m s f y = ∑ i, m i * phi (y - s i) * f i y :=
  mul_div_cancel₀ _ (pos m s hm y).ne'

theorem pi_sum (y : ℝ) : ∑ i, πw m s i y = 1 := by
  unfold πw
  rw [← Finset.sum_div]
  exact div_self (pos m s hm y).ne'

theorem pi_pos (i : ι) (y : ℝ) : 0 < πw m s i y :=
  div_pos (mul_pos (hm i) (phi_pos _)) (pos m s hm y)

theorem pi_le (i : ι) (y : ℝ) : πw m s i y ≤ 1 :=
  (Finset.single_le_sum (f:=fun j => πw m s j y)
    (fun j _ => (pi_pos m s hm j y).le) (Finset.mem_univ i)).trans_eq (pi_sum m s hm y)

theorem var_shift (f : ι → ℝ → ℝ) (y c : ℝ) :
    Var m s f y + (T m s f y - c)^2 = ∑ i, πw m s i y * (f i y - c)^2 := by
  have h : (∑ i, πw m s i y * (f i y - c)^2) =
      T m s (fun i x => f i x ^ 2) y - 2*c*T m s f y + c^2*∑ i, πw m s i y := by
    rw [T_sum,T_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, pi_sum m s hm, Var]
  ring

theorem var_nonneg (f : ι → ℝ → ℝ) (y : ℝ) : 0 ≤ Var m s f y := by
  have h := var_shift m s hm f y (T m s f y)
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (pi_pos m s hm i y).le (sq_nonneg _)

theorem var_range (y : ℝ) :
    Var m s (fun i _ => s i) y ≤ diameter s ^ 2 / 4 := by
  let a := Finset.univ.inf' Finset.univ_nonempty s
  let b := Finset.univ.sup' Finset.univ_nonempty s
  have h := var_shift m s hm (fun i _ => s i) y ((a+b)/2)
  refine (le_add_of_nonneg_right (sq_nonneg _)).trans (h.le.trans ?_)
  calc
    _ ≤ ∑ i, πw m s i y * (diameter s ^ 2 / 4) := by
      apply Finset.sum_le_sum
      intro i hi
      have ha : a ≤ s i := Finset.inf'_le s hi
      have hb : s i ≤ b := Finset.le_sup' s hi
      apply mul_le_mul_of_nonneg_left _ (pi_pos m s hm i y).le
      change (s i - (a+b)/2)^2 ≤ (b-a)^2 / 4
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    _ = _ := by rw [← Finset.sum_mul,pi_sum m s hm,one_mul]

theorem dp (y : ℝ) :
    HasDerivAt (p m s) (-(y-g m s y)*p m s y) y := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => dw m s i y)
  apply h.congr_deriv
  rw [show -(y-g m s y)*p m s y = p m s y*g m s y - y*p m s y by ring,
    g,T_mul m s hm,p,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dT (f : ι → ℝ → ℝ) (y : ℝ) (hf : ∀ i, DifferentiableAt ℝ (f i) y) :
    HasDerivAt (T m s f) ((y-g m s y)*T m s f y - T m s (C s f) y) y := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (dw m s i y).mul (hf i).hasDerivAt)
  have h' : HasDerivAt (fun x => ∑ i, m i*phi (x-s i)*f i x)
      (-(p m s y * T m s (C s f) y)) y := by
    apply h.congr_deriv
    rw [T_mul m s hm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [C]; ring
  apply (h'.div (dp m s hm y) (pos m s hm y).ne').congr_deriv
  rw [← T_mul m s hm f y]
  field_simp [(pos m s hm y).ne']
  ring

theorem dg (y : ℝ) :
    HasDerivAt (g m s) (Var m s (fun i _ => s i) y) y := by
  have h := dT m s hm (fun i _ => s i) y (fun _ => differentiableAt_const _)
  have hh : T m s (C s (fun i _ => s i)) y =
      y * g m s y - T m s (fun i _ => s i ^ 2) y := by
    rw [g,T_sum,T_sum,T_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [C,deriv_const']
    ring
  apply h.congr_deriv
  rw [hh,Var,g]
  ring

theorem dg_le (y : ℝ) : deriv (g m s) y ≤ cD s := by
  rw [(dg m s hm y).deriv]
  exact (var_range m s hm y).trans (le_max_right _ _)

#print axioms dg_le
#print axioms dT
end AppendixF.Post
