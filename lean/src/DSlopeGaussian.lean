import DSlopeTruncBound
import DSlopeMoments

/-! The truncated-normal lemma for every positive Gaussian variance.
The parameter v denotes the Gaussian variance. -/
noncomputable section
namespace AppendixD.Trunc
open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
set_option maxHeartbeats 2200000

def conditional (v : ℝ≥0) (b c : ℝ) :=
  ProbabilityTheory.cond (gaussianReal 0 v) (Icc (c-b) (c+b))
def conditionalVar (v : ℝ≥0) (b c : ℝ) :=
  ∫ x, (x-(∫ y, y ∂conditional v b c))^2 ∂conditional v b c

variable {v : ℝ≥0} {b : ℝ}

lemma prior_pos (hv : 0 < v) (hb : 0 < b) (c : ℝ) :
    IsProbabilityMeasure (conditional v b c) := by
  apply cond_isProbabilityMeasure
  intro he
  have hx := gaussianReal_absolutelyContinuous' 0 hv.ne' he
  rw [Real.volume_Icc] at hx
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < c+b-(c-b))).ne' hx

lemma pdf_shift (hv : 0 < v) (c x : ℝ) :
    gaussianPDFReal 0 v (x+c) = gaussianPDFReal 0 v c * w (1/v) (-c/v) x := by
  have h : 0 < (v:ℝ) := by exact_mod_cast hv
  unfold gaussianPDFReal w
  rw [mul_assoc _ (exp _) (exp _),← exp_add]
  congr 2
  field_simp
  ring

lemma tilted_moment (hv : 0 < v) (hb : 0 < b) (c : ℝ) (j : ℕ) :
    (∫ x, (x-c)^j ∂conditional v b c) =
      M (1/v) b (-c/v) j / M (1/v) b (-c/v) 0 := by
  let _ := prior_pos hv hb c
  let P := gaussianReal 0 v
  let A := Icc (c-b) (c+b)
  let C := ((P A)⁻¹).toReal*gaussianPDFReal 0 v c
  have hu (i : ℕ) :
      (∫ x, (x-c)^i ∂conditional v b c) = C*M (1/v) b (-c/v) i := by
    have hi : (∫ x in A, (x-c)^i ∂P) = ∫ x in A, gaussianPDFReal 0 v x*(x-c)^i := by
      rw [← integral_indicator (show MeasurableSet A from measurableSet_Icc),
        integral_gaussianReal_eq_integral_smul hv.ne',
        ← integral_indicator (show MeasurableSet A from measurableSet_Icc)]
      congr 1
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    change (∫ x, (x-c)^i ∂((P A)⁻¹ • P.restrict A)) = _
    unfold C
    rw [integral_smul_measure,smul_eq_mul,hi,mul_assoc ((P A)⁻¹).toReal (gaussianPDFReal 0 v c) _]
    congr 1
    unfold A
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : c-b ≤ c+b),
      show c-b = -b+c by ring,show c+b = b+c by ring,← intervalIntegral.integral_comp_add_right,
      M_interval hb,← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    rw [pdf_shift hv,add_sub_cancel_right,raw]
    ring
  have h0 := hu 0
  simp only [pow_zero,integral_const,probReal_univ,one_smul] at h0
  rw [hu,eq_div_iff (mass hb _ _).ne',mul_right_comm,← h0,one_mul]

theorem conditional_formula (hv : 0 < v) (hb : 0 < b) (c : ℝ) :
    conditionalVar v b c = V (1/v) b (c/v) := by
  let _ := prior_pos hv hb c
  have hd : Bayes.Band (conditional v b c) (fun x => x) (c-b) (c+b) :=
    ⟨measurable_id,ae_cond_mem measurableSet_Icc⟩
  have hi : Integrable (fun x => x) (conditional v b c) := hd.int continuous_id
  have h1 := tilted_moment hv hb c 1
  simp only [pow_one,integral_sub hi (integrable_const c),integral_const,probReal_univ,one_smul] at h1
  have h2 := tilted_moment hv hb c 2
  rw [hd.square c,h1] at h2
  rw [← reflection hb (1/v) (c/v),← neg_div]
  unfold V mean conditionalVar
  linarith only [h2]

theorem tilted_tail (hv : 0 < v) (hb : 0 < b) :
    AntitoneOn (conditionalVar v b) (Ici 0) ∧
    conditionalVar v b 0 ≤ b^2/(3+2*b^2/(5*v)) := by
  have h : 0 < (v:ℝ) := by exact_mod_cast hv
  constructor
  · intro x hx y hy hxy
    rw [conditional_formula hv hb,conditional_formula hv hb]
    exact decreasing hb _ (mem_Ici.mpr (div_nonneg hx h.le))
      (mem_Ici.mpr (div_nonneg hy h.le)) (div_le_div_of_nonneg_right hxy h.le)
  · rw [conditional_formula hv hb]
    convert upper (p:=1/v) hb (by positivity) (0/v) using 1
    ring

#print axioms tilted_tail
end AppendixD.Trunc
