import FSpreadHermite
/-! Sharp finite polynomial norm formulas. The offset n starts at Hermite order n + 2. -/

noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixE.Series
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000


theorem norm_sq (t : Finset ℕ) (a : ℕ → ℝ) (J : ℕ → ℕ) (hJ : Function.Injective J) :
    (∫ x, phi x * (∑ i ∈ t, a i * H (J i) x)^2) =
      ∑ i ∈ t, (a i)^2 * (J i).factorial := by
  have eq (x : ℝ) : phi x * (∑ i ∈ t, a i * H (J i) x)^2 =
      ∑ i ∈ t, ∑ j ∈ t, (a i*a j) * (ψ (J i) x * H (J j) x) := by
    rw [sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold ψ; ring
  have hi (i j : ℕ) :
      Integrable (fun x => (a i*a j) * (ψ (J i) x * H (J j) x)) volume :=
    (pair_good _ _).1.const_mul _
  simp_rw [eq]
  rw [integral_finsetSum t (fun i _ => integrable_finsetSum t (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i hit => ?_
  rw [integral_finsetSum t (fun j _ => hi i j)]
  simp_rw [integral_const_mul,hermite_orthogonal,hJ.eq_iff]
  rw [Finset.sum_eq_single_of_mem i hit]
  · simp [sq]
  · intro j _ hji; simp [Ne.symm hji]

def moment (W : Measure ℝ) (j : ℕ) := ∫ w, w^j ∂W
def segment (W : Measure ℝ) (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range k, Polynomial.C (moment W (j+n+2) / (j+n+2).factorial) * HP (j+n+2)

theorem segment_eval (W : Measure ℝ) (n k : ℕ) (x : ℝ) :
    (segment W n k).eval x =
    ∑ j ∈ Finset.range k, moment W (j+n+2) / (j+n+2).factorial * H (j+n+2) x := by
  simp [segment,Polynomial.eval_finsetSum,eval_HP]

theorem dsegment (W : Measure ℝ) (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (segment W n k).eval t)
      (∑ j ∈ Finset.range k, moment W (j+n+2) / (j+n+1).factorial * H (j+n+1) x) x := by
  simp_rw [segment_eval]
  apply HasDerivAt.fun_sum
  intro j _
  refine ((dH (j+n+1) x).const_mul (moment W (j+n+2) / (j+n+2).factorial)).congr_deriv ?_
  rw [Nat.factorial_succ (j+n+1)]
  push_cast
  field_simp

theorem dsegment_eval (W : Measure ℝ) (n k : ℕ) (x : ℝ) :
    deriv (fun t => (segment W n k).eval t) x =
      ∑ j ∈ Finset.range k, moment W (j+n+2) / (j+n+1).factorial * H (j+n+1) x :=
  (dsegment W n k x).deriv

theorem segment_norm (W : Measure ℝ) (c : ℝ) (n k : ℕ) :
    (∫ x, phi x * deriv (fun t => (segment W n k).eval t) x ^ 2) +
    c * (∫ x, phi x * (segment W n k).eval x ^ 2) =
    ∑ j ∈ Finset.range k, (↑(j+n+2)+c) * moment W (j+n+2)^2 / (j+n+2).factorial := by
  simp_rw [dsegment_eval,segment_eval]
  rw [norm_sq _ (fun j => moment W (j+n+2) / (j+n+1).factorial)
        (fun j => j+n+1) (by intro i j he; dsimp at he; omega),
      norm_sq _ (fun j => moment W (j+n+2) / (j+n+2).factorial)
        (fun j => j+n+2) (by intro i j he; dsimp at he; omega),
      Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.factorial_succ (j+n+1)]
  push_cast
  field_simp
  ring

variable {W : Measure ℝ} [IsProbabilityMeasure W] {b : ℝ}
theorem power_integrable (hb : ∀ᵐ w ∂W, |w| ≤ b) (n : ℕ) :
    Integrable (fun w => w^n) W := by
  refine (integrable_const (b^n)).mono' (by fun_prop) ?_
  filter_upwards [hb] with w hw
  rw [norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hw _

theorem moment_bound (hb : ∀ᵐ w ∂W, |w| ≤ b) (j : ℕ) :
    |moment W (j+2)| ≤ moment W 2 * b^j := by
  unfold moment
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (power_integrable hb _).abs ((power_integrable hb 2).mul_const _) ?_)
  filter_upwards [hb] with w hw
  rw [abs_pow,pow_add,mul_comm,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw _) (sq_nonneg _)

def term (b c : ℝ) (j : ℕ) : ℝ := (↑(j+2)+c) * b^(2*j) / (j+2).factorial
def tail (b c : ℝ) (n : ℕ) := ∑' j, term b c (j+n)

theorem term_nonneg (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ term b c j := by
  unfold term
  rw [pow_mul]
  positivity

theorem summable_term (b : ℝ) {c : ℝ} (hc : 0 ≤ c) : Summable (term b c) := by
  refine Summable.of_nonneg_of_le (term_nonneg b hc) ?_
    ((Real.summable_pow_div_factorial (b^2)).mul_left (1+c))
  intro j
  unfold term
  rw [pow_mul,Nat.factorial_succ (j+1),Nat.factorial_succ j]
  push_cast
  field_simp
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hk : (↑j + 2 + c : ℝ) ≤ (1+c) * (↑j+1) * (↑j+1+1) := by
    nlinarith [mul_nonneg hj hc,mul_nonneg (sq_nonneg (j:ℝ)) hc]
  nlinarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (b^2)^j by positivity)]

theorem tail_zero (b c : ℝ) : Tendsto (tail b c) atTop (𝓝 0) :=
  tendsto_sum_nat_add (term b c)

theorem segment_bound (hb : ∀ᵐ w ∂W, |w| ≤ b) {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) :
    (∫ x, phi x * deriv (fun t => (segment W n k).eval t) x ^ 2) +
    c * (∫ x, phi x * (segment W n k).eval x ^ 2) ≤
      moment W 2 ^ 2 * tail b c n := by
  rw [segment_norm]
  have h := ((summable_nat_add_iff n).mpr (summable_term b hc)).sum_le_tsum
    (Finset.range k) (fun j _ => term_nonneg b hc (j+n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg (moment W 2)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) (moment_bound hb (j+n)) 2
  rw [sq_abs,mul_pow,← pow_mul,mul_comm (j+n) 2] at he
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤ (↑(j+n+2):ℝ)+c by positivity))
    (show 0 ≤ ((j+n+2).factorial:ℝ) by positivity)) ?_
  unfold term
  exact le_of_eq (by ring)

#print axioms segment_norm
#print axioms segment_bound
end AppendixF.Spread
