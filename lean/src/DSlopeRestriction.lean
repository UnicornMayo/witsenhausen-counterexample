import DSlopeCancellation

/-! Compare the posterior of the whole action law with the one obtained
by restricting the initial state to a branch. No division by the exterior
mass is used, so the comparison also covers a null exterior. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1800000

variable {L U a b s k l : ℝ} {S g g₀ : ℝ → ℝ}

theorem restriction {y c : ℝ} {f : ℝ → ℝ}
    (hp : source (Icc L U) ≠ 0) (hs : Measurable S)
    (hi : Integrable f (posterior source S y))
    (hin : c ≤ ∫ x, f x ∂posterior (group L U) S y)
    (hout : ∀ᵐ x ∂source.restrict (Icc L U)ᶜ, c ≤ f x) :
    c ≤ ∫ x, f x ∂posterior source S y := by
  let _ : IsProbabilityMeasure (group L U) := cond_isProbabilityMeasure hp
  rw [posterior_integral hs,le_div_iff₀ (den_pos hs y),den] at hin ⊢
  have hpos : 0 < ((source (Icc L U))⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hp (measure_ne_top _ _))
  unfold group ProbabilityTheory.cond at hin
  rw [integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm] at hin
  have hc := le_of_mul_le_mul_left hin hpos
  have hli : Integrable (lk S y) source := lk_int hs y
  have hfi := weighted_int hs y hi
  have ho : (∫ x in (Icc L U)ᶜ, c*lk S y x ∂source) ≤ ∫ x in (Icc L U)ᶜ, lk S y x*f x ∂source := by
    apply integral_mono_ae (hli.const_mul c).integrableOn hfi.integrableOn
    filter_upwards [hout] with x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hx (lk_pos _ _ _).le
  rw [integral_const_mul] at ho
  rw [← integral_add_compl measurableSet_Icc hli,← integral_add_compl measurableSet_Icc hfi,mul_add]
  exact add_le_add hc ho

def Separated (S : ℝ → ℝ) (L U a b k l : ℝ) : Prop :=
  Gap.order k l ∧ ∀ᵐ x ∂source.restrict (Icc L U)ᶜ, b+k ≤ S x ∨ S x ≤ a-l

theorem comparison_aux (hp : source (Icc L U) ≠ 0)
    (hf : Fitted source S g) (hg : Fitted (group L U) S g₀)
    (h : Band (group L U) S a b) (hs : s ∈ Icc a b)
    (hw : b-a ≤ Gap.W) (hd : Separated S L U a b k l) (z : ℝ) :
    combo (group L U) S s z - (g₀ (s+z)-s)^2 -
      Gap.total k l (fun z => g₀ (s+z)-s) z ≤ combo source S s z := by
  let _ : IsProbabilityMeasure (group L U) := cond_isProbabilityMeasure hp
  unfold combo Bayes.kernel
  refine restriction hp hf.measurable (hf.integrable_moment _ _ _) ?_ ?_
  · linarith only [Gap.fee_pos k l (fun z => g₀ (s+z)-s) z]
  filter_upwards [hd.2] with x hx
  have hm : g₀ (s+z)-s ∈ Icc (-Gap.W) Gap.W := by
    have hv := hg.bounded h (s+z)
    constructor <;> linarith [hv.1,hv.2,hs.1,hs.2]
  have hu : variance (group L U) S g₀ (s+z) ≤ Gap.W^2/4 :=
    (hg.var_le h _).trans (by nlinarith [hs.1,hs.2])
  have hy : k ≤ S x-s ∨ l ≤ -(S x-s) := by
    rcases hx with hx|hx
    · exact Or.inl (by linarith [hs.2])
    · exact Or.inr (by linarith [hs.1])
  have hx' := Gap.replace (m:=fun z => g₀ (s+z)-s) (z:=z) hd.1 hm hu hy
  have hh := hg.kernel h s z (Slope.D z)
  unfold Bayes.kernel at hh
  linarith only [hx',hh]

theorem restricted (hp : source (Icc L U) ≠ 0)
    (hf : Fitted source S g) (hg : Fitted (group L U) S g₀)
    (h : Band (group L U) S a b) (hs : s ∈ Icc a b)
    (hw : b-a ≤ Gap.W) (hd : Separated S L U a b k l) :
    2-4*n (group L U) S g₀ s-0.032 ≤ curve g s+1.25*risk g s := by
  let _ : IsProbabilityMeasure (group L U) := cond_isProbabilityMeasure hp
  let _ := NormalTail.probability
  let m := fun z => g₀ (s+z)-s
  have hmono : Monotone m := fun _ _ he => sub_le_sub_right (hg.monotone (add_le_add_right he s)) s
  have hm (z : ℝ) : m z ∈ Icc (-Gap.W) Gap.W := by
    have hv := hg.bounded h (s+z)
    unfold m
    constructor <;> linarith [hv.1,hv.2,hs.1,hs.2]
  obtain ⟨hi,hu⟩ := Gap.total_bound hd.1 hmono hm
  have hmi := hg.bounded_int (ξ:=NormalTail.μ) h s (f:=fun v => (v-s)^2) (by fun_prop)
  have he : Integrable (fun z => combo (group L U) S s z - m z^2) NormalTail.μ :=
    (hg.integrable_combo s).sub hmi
  have hl := integral_mono (he.sub hi) (hf.integrable_combo s)
    (comparison_aux hp hf hg h hs hw hd)
  simp only [Pi.sub_apply] at hl
  rw [integral_sub he hi,integral_sub (hg.integrable_combo s) hmi] at hl
  rw [hf.kernel_combined]
  unfold m at hl hu
  linarith only [hl,hu,hg.isolated h s]

#print axioms restricted
end AppendixD.Bayes
