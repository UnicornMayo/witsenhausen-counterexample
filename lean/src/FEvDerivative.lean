import ESeriesHeatCenter

/-! Appendix F.2. All-order differentiation in the signed log mass ratio.
The same integral argument applies to K and the residual kernel. -/
noncomputable section
namespace AppendixF.Even
open Real MeasureTheory Set Filter Topology AppendixA AppendixE AppendixE.Series
open AppendixE.Series.Thermal
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def G (d L : ℝ) := ∫ z, phi z * Space.K (d*z-L)
def Gk (d L : ℝ) (k : ℕ) := (-1:ℝ)^k * iteratedDeriv k (G d) L
def error (d : ℝ) (n : ℕ) (L : ℝ) :=
  (remainder d (L/d) 0 - approx d (L/d) 0 (2*n))/d

theorem smooth_kernel {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f volume)
    (d L : ℝ) (k : ℕ) :
    HasDerivAt (fun z => ∫ t, f t * ψ k ((t+z)/d))
      ((-1/d)*(∫ t, f t * ψ (k+1) ((t+L)/d))) L := by
  let F := fun (i : ℕ) (z t : ℝ) => f t * ψ i ((t+z)/d)
  have hcont (i : ℕ) (z : ℝ) : Continuous (F i z) := by
    have ht := psi_cont i
    unfold F
    fun_prop
  have hb (i : ℕ) (z t : ℝ) : ‖F i z t‖ ≤ |f t| *(phi 0 * μ i) := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (psi_bound _ _) (abs_nonneg _)
  have hInt : Integrable (F k L) volume := Integrable.mono'
    (hi.abs.mul_const _) (hcont _ _).aestronglyMeasurable (.of_forall (hb k L))
  rw [←integral_const_mul]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F k) (F':=fun z t => (-1/d)*F (k+1) z t) (univ_mem (f:=𝓝 L))
    (.of_forall fun z => (hcont _ _).aestronglyMeasurable) hInt
    ((hcont _ _).const_mul _).aestronglyMeasurable ?_
    ((hi.abs.mul_const (phi 0 * μ (k+1))).const_mul |(-1:ℝ)/d|) ?_).2
  · refine .of_forall fun t z _ => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)
  · refine .of_forall fun t z _ => ?_
    refine (((dpsi k _).comp z (((hasDerivAt_id' z).const_add t).div_const d)).const_mul
      (f t)).congr_deriv ?_
    unfold F
    ring

theorem derivative_center (d L : ℝ) (k : ℕ) :
    HasDerivAt (fun z => center d z k) ((-1/d)*center d L (k+1)) L :=
  smooth_kernel Space.K_cont Space.K1_int _ _ _

theorem derivative_remainder (d L : ℝ) (k : ℕ) :
    HasDerivAt (fun z => remainder d (z/d) k) ((-1/d)*remainder d (L/d) (k+1)) L := by
  have h := smooth_kernel res_cont (Space.K1_int.sub (lap_int (by norm_num))) d L k
  have he (t z : ℝ) : (t+z)/d=z/d+t/d := by ring
  simp_rw [he] at h
  exact h

theorem derivative_approx (d L : ℝ) (k m : ℕ) :
    HasDerivAt (fun z => approx d (z/d) k m) ((-1/d)*approx d (L/d) (k+1) m) L := by
  unfold approx
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  refine ((((dpsi (k+j) _).comp L ((hasDerivAt_id' L).div_const d)).const_mul
      ((-1:ℝ)^j * remCoeff j)).div_const _).congr_deriv ?_
  rw [show k+j+1=k+1+j by omega]
  ring

theorem iterated_scaled {F : ℕ → ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ k z, HasDerivAt (F k) ((-1/d)*F (k+1) z) z) (k : ℕ) :
    iteratedDeriv k (fun z => F 0 z/d) = fun z => (-1:ℝ)^k * F k z / d^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    refine ((((h k z).const_mul ((-1:ℝ)^k)).div_const (d^(k+1))).congr_deriv ?_).deriv
    rw [pow_succ d (k+1),pow_succ (-1:ℝ)]
    field_simp

theorem G_integral {d : ℝ} (hd : 0 < d) (L : ℝ) :
    G d L = center d L 0/d := by
  rw [center_eq hd]
  simp [heat,H,G,hd.ne']

theorem Gk_eq {d : ℝ} (hd : 0 < d) (L : ℝ) (k : ℕ) :
    Gk d L k = heat d L k := by
  have h := iterated_scaled (F:=fun i z => center d z i) hd
    (fun i z => derivative_center d z i) k
  rw [Gk,show G d = fun z => center d z 0/d from funext (G_integral hd),h]
  dsimp only
  rw [center_eq hd]
  rw [←mul_div_assoc,←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  field_simp

theorem error_deriv {d : ℝ} (hd : 0 < d) (n k : ℕ) (L : ℝ) :
    iteratedDeriv k (error d n) L =
      (-1:ℝ)^k * (remainder d (L/d) k - approx d (L/d) k (2*n))/d^(k+1) := by
  apply congrFun (iterated_scaled
    (F:=fun i z => remainder d (z/d) i - approx d (z/d) i (2*n)) hd ?_ k)
  intro i z
  exact ((derivative_remainder d z i).sub (derivative_approx d z i (2*n))).congr_deriv
    (mul_sub _ _ _).symm

theorem error_bound {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) (k : ℕ) (L : ℝ) :
    |iteratedDeriv k (error d n) L| ≤
      2*phi 0 * μ (2*n+k) / ((3/2:ℝ)^(2*n+1) * d^(2*n+k+1)) := by
  rw [error_deriv hd,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (by positivity : 0 < d^(k+1))]
  apply le_trans (div_le_div_of_nonneg_right
    (residual_error hd (L/d) k (2*n) (by omega)) (by positivity))
  apply le_of_eq
  rw [radius,show (2/3:ℝ)=(3/2)⁻¹ by norm_num,inv_pow,add_assoc (2*n) k 1,
    pow_add d (2*n) (k+1)]
  ring

#print axioms Gk_eq
#print axioms error_bound
end AppendixF.Even
