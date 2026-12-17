import ESeriesHeatFlank

/-! Complementary error function for the two initial half-line terms. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

def erfc (x : ℝ) := 2/√π * (∫ t in Ioi x, exp (-t^2))

theorem tail_erfc (x : ℝ) :
    (∫ y in Ioi x, phi y) = erfc (x/√2)/2 := by
  let f (t : ℝ) := √2*t
  have hp : 0 < √(2:ℝ) := by positivity
  have hs : f '' Ioi (x/√2) = Ioi x := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (div_lt_iff₀' hp).mp ht
    intro hy
    exact ⟨y/√2,div_lt_div_of_pos_right hy hp,mul_div_cancel₀ _ hp.ne'⟩
  have hm : MonotoneOn f (Ioi (x/√2)) :=
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hp.le
  have hd (t : ℝ) (_ : t ∈ Ioi (x/√2)) :
      HasDerivWithinAt f (√2) (Ioi (x/√2)) t := by
    exact (((hasDerivAt_id' t).const_mul (√2)).congr_deriv (mul_one _)).hasDerivWithinAt
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm phi
  have he (t : ℝ) : √2 * phi (f t) = exp (-t^2)/√π := by
    unfold f phi
    rw [mul_pow,sq_sqrt (by norm_num),show -(2*t^2)/2= -t^2 by ring,
      Real.sqrt_mul (by norm_num)]
    field_simp
  simp only [hs,smul_eq_mul,he,integral_div] at h
  rw [h,erfc];ring

theorem V_zero {D s : ℝ} (hD : 0 < D) (hs : s^2=1) (L : ℝ) :
    V D L s 0 = D*exp (D^2/8+s*L/2)*erfc ((D/2+s*(L/D))/√2)/2 := by
  rw [flank_zero hD hs,tail_erfc];ring

#print axioms V_zero
end AppendixE.Series.Thermal
