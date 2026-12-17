import DTwoSides
import DVariableKernel

/-! Comparison with a restricted action distribution. -/
noncomputable section
namespace AppendixD.Variable
open Real Set MeasureTheory ProbabilityTheory AppendixA Bayes
set_option maxHeartbeats 1900000

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {A : Set ℝ}
variable {S : ℝ → ℝ} {a b r s W k l : ℝ}

theorem restriction (hA : MeasurableSet A) {y c : ℝ} {f : ℝ → ℝ}
    (hp : ν A ≠ 0) (hs : Measurable S)
    (hi : Integrable f (posterior ν S y))
    (hin : c ≤ ∫ x, f x ∂posterior (ProbabilityTheory.cond ν A) S y)
    (hout : ∀ᵐ x ∂ν.restrict Aᶜ, c ≤ f x) :
    c ≤ ∫ x, f x ∂posterior ν S y := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond ν A) := cond_isProbabilityMeasure hp
  rw [posterior_integral hs,le_div_iff₀ (den_pos hs y),den] at hin ⊢
  have hpos : 0 < ((ν A)⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hp (measure_ne_top _ _))
  unfold ProbabilityTheory.cond at hin
  rw [integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm] at hin
  have hc := le_of_mul_le_mul_left hin hpos
  have hli : Integrable (lk S y) ν := lk_int hs y
  have hfi := weighted_int hs y hi
  have ho : (∫ x in Aᶜ, c*lk S y x ∂ν) ≤ ∫ x in Aᶜ, lk S y x*f x ∂ν := by
    apply integral_mono_ae (hli.const_mul c).integrableOn hfi.integrableOn
    filter_upwards [hout] with x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hx (lk_pos _ _ _).le
  rw [integral_const_mul] at ho
  rw [← integral_add_compl hA hli,← integral_add_compl hA hfi,mul_add]
  exact add_le_add hc ho


theorem comparison (hA : MeasurableSet A) (hp : ν A ≠ 0)
    (h : Band (ProbabilityTheory.cond ν A) S a b) (hs : s ∈ Icc a b)
    (hw : b-a ≤ W) (hk : 2*W < k) (hl : 2*W < l)
    (hd : ∀ᵐ x ∂ν.restrict Aᶜ, b+k ≤ S x ∨ S x ≤ a-l) (r z : ℝ) :
    let ρ := ProbabilityTheory.cond ν A
    let m := fun u => fit ρ S (s+u)-s
    combo r ρ S s z - (m z)^2 - total r W k l m z ≤ combo r ν S s z := by
  let ρ := ProbabilityTheory.cond ν A
  let _ : IsProbabilityMeasure ρ := cond_isProbabilityMeasure hp
  let m := fun u => fit ρ S (s+u)-s
  have hg := fitted ρ h.measurable
  have hw' : 0 ≤ W := by linarith only [hs.1,hs.2,hw]
  change combo r ρ S s z - (m z)^2 - total r W k l m z ≤ combo r ν S s z
  refine restriction hA hp h.measurable ((fitted ν h.measurable).integrable_moment _ _ _) ?_ ?_
  · change _ ≤ combo r ρ S s z
    linarith only [fee_pos r W k l m z]
  filter_upwards [hd] with x hx
  have hm : m z ∈ Icc (-W) W := by
    have hv := hg.bounded h (s+z)
    unfold m
    constructor <;> linarith only [hv.1,hv.2,hs.1,hs.2,hw]
  have hu : variance ρ S (fit ρ S) (s+z) ≤ W^2/4 :=
    (hg.var_le h _).trans (by nlinarith [hs.1,hs.2])
  have hy : k ≤ S x-s ∨ l ≤ -(S x-s) := by
    rcases hx with hx|hx
    · exact Or.inl (by linarith [hs.2])
    · exact Or.inr (by linarith [hs.1])
  have hh := replace (r:=r) (m:=m) (z:=z) hw' hk hl hm hu hy
  rw [combo,fit_kernel h.measurable]
  unfold m at hh ⊢
  linarith only [hh]

/-- Equation slow-restricted for an arbitrary probability space on the
real line, measurable signal, and measurable conditioning event.
k is the right separation and l is the left separation. -/
theorem slow_restricted (hr : 5/4 ≤ r) (hA : MeasurableSet A) (hp : ν A ≠ 0)
    (h : Band (ProbabilityTheory.cond ν A) S a b) (hs : s ∈ Icc a b)
    (hw : b-a ≤ W) (hk : 2*W < k) (hl : 2*W < l)
    (hd : ∀ᵐ x ∂ν.restrict Aᶜ, b+k ≤ S x ∨ S x ≤ a-l) :
    let ρ := ProbabilityTheory.cond ν A
    2 - 4*n ρ S (fit ρ S) s - delta r W l - delta r W k ≤
      curve (fit ν S) s + r*risk (fit ν S) s := by
  let ρ := ProbabilityTheory.cond ν A
  let _ : IsProbabilityMeasure ρ := cond_isProbabilityMeasure hp
  let _ := prob hr
  let m := fun z => fit ρ S (s+z)-s
  have hg := fitted ρ h.measurable
  have hmono : Monotone m := fun _ _ he => sub_le_sub_right (hg.monotone (add_le_add_right he s)) s
  have hm (z : ℝ) : m z ∈ Icc (-W) W := by
    have hv := hg.bounded h (s+z)
    unfold m
    constructor <;> linarith only [hv.1,hv.2,hs.1,hs.2,hw]
  have hw' : 0 ≤ W := by linarith only [hs.1,hs.2,hw]
  obtain ⟨hi,hu⟩ := total_bound hr hw' hk hl hmono hm
  have hmi : Integrable (fun z => m z^2) (μ r) :=
    hg.bounded_int (ξ:=μ r) h s (f:=fun v => (v-s)^2) (by fun_prop)
  have h₁ := (kernel_identity (ν:=ρ) hr h.measurable s).1
  obtain ⟨h₂,h₃⟩ := kernel_identity (ν:=ν) hr h.measurable s
  have he : Integrable (fun z => combo r ρ S s z - m z^2) (μ r) := h₁.sub hmi
  have hc := integral_mono (he.sub hi) h₂ (comparison hA hp h hs hw hk hl hd r)
  simp only [Pi.sub_apply] at hc
  rw [integral_sub he hi,integral_sub h₁ hmi] at hc
  change 2 - 4*n ρ S (fit ρ S) s - delta r W l - delta r W k ≤ _
  have hb := mul_le_mul_of_nonneg_left hc (show 0 ≤ r by linarith)
  have his := isolated (ν:=ρ) hr h s
  unfold m at hb hu
  linarith only [hb,hu,his,h₃]

theorem action_law (hr : 5/4 ≤ r) (hp : ν (Icc a b) ≠ 0) (hs : s ∈ Icc a b)
    (hw : b-a ≤ W) (hk : 2*W < k) (hl : 2*W < l)
    (hd : ∀ᵐ x ∂ν.restrict (Icc a b)ᶜ, b+k ≤ x ∨ x ≤ a-l) :
    let ρ := ProbabilityTheory.cond ν (Icc a b)
    2 - 4*n ρ id (fit ρ id) s - delta r W l - delta r W k ≤
      curve (fit ν id) s + r*risk (fit ν id) s := by
  have hh : Band (ProbabilityTheory.cond ν (Icc a b)) id a b := by
    refine ⟨measurable_id,?_⟩
    exact ae_cond_mem measurableSet_Icc
  exact slow_restricted hr measurableSet_Icc hp hh hs hw hk hl hd
end AppendixD.Variable
