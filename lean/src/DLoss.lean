import DVariable
/-! Loss at a variable gap, including a finite real supremum. -/
noncomputable section
namespace AppendixD.Variable
open Real Set MeasureTheory AppendixA Bayes
set_option maxHeartbeats 1700000

variable {r W k : ℝ}
def T (W k d : ℝ) := k-d-W^2/(4*(k+d))
def I (r b : ℝ) := r * ∫ z, max 0 (D r z - b) ∂μ r
def J (r W k d : ℝ) := r * ∫ z, Branch.loss k W (D r z) d ∂μ r
def tail (r k z : ℝ) := (max 0 (D r z/2-k))^2
def fees (r W k : ℝ) := (fun d => J r W k d - r*d^2) '' Icc 0 W
def delta (r W k : ℝ) := r * (∫ z, tail r k z ∂μ r) + sSup (fees r W k)

theorem J_eq {d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) :
    J r W k d = (k+d)*I r (T W k d) := by
  have hp : 0 < k+d := by positivity
  have he (z : ℝ) : Branch.loss k W (D r z) d = (k+d)*max 0 (D r z - T W k d) := by
    rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    unfold Branch.loss Branch.raw T
    congr 1
    field_simp
    ring
  unfold I J
  simp_rw [he]
  rw [integral_const_mul]
  ring

theorem integrable_loss {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {X d : Ω → ℝ} {M : ℝ} (W k : ℝ) (hX : Measurable X) (hd : Measurable d)
    (hi : Integrable X ν) (hb : ∀ z, |d z| ≤ M) :
    Integrable (fun z => Branch.loss k W (X z) (d z)) ν := by
  apply Integrable.mono' ((hi.abs.const_mul (|k|+M)).add (integrable_const (W^2/4+M^2)))
  · apply Measurable.aestronglyMeasurable
    unfold Branch.loss Branch.raw
    fun_prop
  refine Filter.Eventually.of_forall ?_
  intro z
  have h0 := (abs_nonneg _).trans (hb z)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Branch.loss k W (X z) (d z) from le_max_left _ _)]
  simp only [Pi.add_apply,Branch.loss,Branch.raw]
  have hp := pow_le_pow_left₀ (abs_nonneg (d z)) (hb z) 2
  rw [sq_abs] at hp
  apply max_le (by positivity)
  have hx : (k+d z)*X z ≤ (|k|+M)*|X z| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hb z])) (abs_nonneg _)
  linarith only [hx,hp,sq_nonneg k]

lemma tail_int (hr : 5/4 ≤ r) (hk : 0 ≤ k) : Integrable (tail r k) (μ r) := by
  apply (Dsq hr).mono'
  · have := (increasing hr).measurable
    unfold tail
    fun_prop
  refine Filter.Eventually.of_forall fun z => ?_
  unfold tail
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (D r z)]
  apply pow_le_pow_left₀ (le_max_left _ _)
  exact max_le (abs_nonneg _) (by linarith [le_abs_self (D r z),abs_nonneg (D r z)])

lemma fees_bdd (hr : 5/4 ≤ r) (hw : 0 ≤ W) (k : ℝ) : BddAbove (fees r W k) := by
  let _ := prob hr
  let U (z : ℝ) := (|k|+W)*|D r z|+(W^2/4+W^2)
  have hi : Integrable U (μ r) := ((Dint hr).abs.const_mul _).add (integrable_const _)
  refine ⟨r*(∫ z, U z ∂μ r), ?_⟩
  rintro _ ⟨d,hd,rfl⟩
  have h0 : 0 ≤ r := by linarith
  refine (sub_le_self _ (mul_nonneg h0 (sq_nonneg _))).trans ?_
  have hb : |d| ≤ W := by rw [abs_of_nonneg hd.1]; exact hd.2
  apply mul_le_mul_of_nonneg_left _ h0
  refine integral_mono (integrable_loss W k (increasing hr).measurable
    (measurable_const (a := d)) (Dint hr) (fun _ => hb)) hi ?_
  intro z
  unfold Branch.loss Branch.raw U
  apply max_le (by positivity)
  have hx : (k+d)*D r z ≤ (|k|+W)*|D r z| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  linarith only [hx,pow_le_pow_left₀ hd.1 hd.2 2,sq_nonneg k]

def side (r W k : ℝ) (d : ℝ → ℝ) (z : ℝ) :=
  Branch.loss k W (D r z) (d z) - (d z)^2 + tail r k z

/-- Independent-copy interchange for one orientation. -/
theorem charge (hr : 5/4 ≤ r) (hk : 2*W < k) {d : ℝ → ℝ}
    (hd : ∀ z, d z ∈ Icc 0 W) (ha : Antitone d) :
    Integrable (side r W k d) (μ r) ∧ r * (∫ z, side r W k d z ∂μ r) ≤ delta r W k := by
  let _ := prob hr
  have hw : 0 ≤ W := (hd 0).1.trans (hd 0).2
  have hb (z : ℝ) : |d z| ≤ W := by rw [abs_of_nonneg (hd z).1]; exact (hd z).2
  have h₁ := integrable_loss W k (increasing hr).measurable ha.measurable (Dint hr) hb
  have h₂ := integrable_loss W k ((increasing hr).measurable.comp measurable_fst)
    (ha.measurable.comp measurable_snd) ((Dint hr).comp_fst (μ r)) (fun z => hb z.2)
  have hs : Integrable (fun z => (d z)^2) (μ r) := by
    apply Integrable.mono' (integrable_const (W^2)) (ha.measurable.pow_const _).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hd z).1 (hd z).2 _
  simp only [Function.comp_apply] at h₂
  have he := Branch.independent_loss hk hd (increasing hr) ha h₁ h₂
  rw [integral_prod_symm _ h₂] at he
  have ht := tail_int hr (show 0 ≤ k by linarith)
  have hc : (∫ y, r*(∫ z, Branch.loss k W (D r z) (d y) ∂μ r) ∂μ r) ≤
      (∫ y, sSup (fees r W k) + r*(d y)^2 ∂μ r) := by
    apply integral_mono (h₂.integral_prod_right.const_mul r)
      ((integrable_const _).add (hs.const_mul r))
    intro y
    exact sub_le_iff_le_add.mp (le_csSup (fees_bdd hr hw k)
      (show J r W k (d y) - r*(d y)^2 ∈ fees r W k from ⟨_,hd y,rfl⟩))
  rw [integral_const_mul,integral_add (integrable_const _) (hs.const_mul r),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hc
  refine ⟨(h₁.sub hs).add ht,?_⟩
  unfold side delta
  have hi : Integrable (fun z => Branch.loss k W (D r z) (d z) - d z^2) (μ r) := h₁.sub hs
  rw [integral_add hi ht, integral_sub h₁ hs]
  linarith only [hc,mul_le_mul_of_nonneg_left he (show 0 ≤ r by linarith)]
end AppendixD.Variable
