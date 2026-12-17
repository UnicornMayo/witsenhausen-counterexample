import DSlopeState
import DSlopeTruncBound
import DSlopeMoments

/-! Apply the tilted interval calculation to the actual initial-state law. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixD.Trunc
set_option maxHeartbeats 2100000
variable {L U : ℝ}

theorem integral_group (L U : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂group L U) =
      ((source (Icc L U))⁻¹).toReal * ∫ x in Icc L U, gaussianPDFReal 0 25 x*f x := by
  unfold group ProbabilityTheory.cond
  rw [integral_smul_measure,smul_eq_mul,← integral_indicator measurableSet_Icc,
    integral_gaussianReal_eq_integral_smul (by norm_num),← integral_indicator measurableSet_Icc]
  congr 2
  ext x
  by_cases hx : x ∈ Icc L U <;> simp [hx]

lemma pdf_translate (c x : ℝ) :
    gaussianPDFReal 0 25 (x+c) = gaussianPDFReal 0 25 c * w (1/25) (-c/25) x := by
  unfold gaussianPDFReal w
  rw [mul_assoc _ (exp _) (exp _),← exp_add]
  congr 2
  norm_num
  ring

theorem group_raw {c b : ℝ} (h : L < U) (hl : L = c-b) (hu : U = c+b) (j : ℕ) :
    (∫ x, (x-c)^j ∂group L U) =
      (((source (Icc L U))⁻¹).toReal * gaussianPDFReal 0 25 c) * M (1/25) b (-c/25) j := by
  have hb : 0 < b := by linarith
  rw [integral_group,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h.le,
    show L = -b+c by linarith,show U = b+c by linarith,
    ← intervalIntegral.integral_comp_add_right,M_interval hb,mul_assoc ((source _)⁻¹).toReal (gaussianPDFReal _ _ _) _,
    ← intervalIntegral.integral_const_mul (gaussianPDFReal 0 25 c)]
  congr 2
  ext x
  rw [pdf_translate,add_sub_cancel_right,raw]
  ring

theorem group_moment {c b : ℝ} (h : L < U) (hl : L = c-b) (hu : U = c+b) (j : ℕ) :
    (∫ x, (x-c)^j ∂group L U) = M (1/25) b (-c/25) j / M (1/25) b (-c/25) 0 := by
  let _ := group_prob h
  have hb : 0 < b := by linarith
  have h0 := group_raw h hl hu 0
  simp only [pow_zero,integral_const,probReal_univ,one_smul] at h0
  rw [group_raw h hl hu,eq_div_iff (mass hb _ _).ne']
  linarith only [congrArg (fun v => v*M (1/25) b (-c/25) j) h0]

theorem group_id (L U : ℝ) : Band (group L U) (fun x => x) L U :=
  ⟨measurable_id,group_mem _ _⟩

theorem state_identity {c b : ℝ} (h : L < U) (hl : L = c-b) (hu : U = c+b) :
    stateVar L U = V (1/25) b (c/25) := by
  let _ := group_prob h
  have hb : 0 < b := by linarith
  have hi : Integrable (fun x => x) (group L U) := (group_id L U).int continuous_id
  have h1 := group_moment h hl hu 1
  simp only [pow_one,integral_sub hi (integrable_const c),integral_const,probReal_univ,one_smul] at h1
  have h2 := group_moment h hl hu 2
  rw [(group_id L U).square c,h1] at h2
  rw [← reflection hb (1/25) (c/25),← neg_div]
  unfold V mean stateVar
  linarith only [h2]

theorem state_shift {d : ℝ} (h : L < U) (hc : 0 ≤ L+U) (hd : 0 ≤ d) :
    stateVar (L+d) (U+d) ≤ stateVar L U := by
  let b := (U-L)/2
  let c := (U+L)/2
  have hb : 0 < b := by unfold b; linarith
  have hp : 0 ≤ c := by unfold c; linarith
  rw [state_identity (c:=c+d) (b:=b) (by linarith : L+d < U+d)
      (by unfold b c; ring) (by unfold b c; ring),
    state_identity (c:=c) (b:=b) h (by unfold b c; ring) (by unfold b c; ring)]
  exact decreasing hb (1/25) (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
    (by linarith)

theorem state_bound (h : L < U) :
    stateVar L U ≤ ((U-L)/2)^2 / (3+2*((U-L)/2)^2/(5*25)) := by
  rw [state_identity (c:=(U+L)/2) (b:=(U-L)/2) h (by ring) (by ring)]
  convert upper (p:=1/25) (b:=(U-L)/2) (by linarith) (by norm_num) ((U+L)/2/25) using 1
  ring

theorem state_581 (h : L < U) (hw : U-L ≤ 8.76) : stateVar L U ≤ 5.81 := by
  apply (state_bound h).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h.le) hw 2]

#print axioms state_shift
#print axioms state_bound
#print axioms state_581
end AppendixD.Bayes
