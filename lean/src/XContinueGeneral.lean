import XContinueField

/-! Lemma E.7 for matching reference intervals and arbitrary coefficient
profiles. Each group may have its own cubic allowance. -/
noncomputable section
namespace WitsExt.Continuation.Field
open MeasureTheory Real Set AppendixD.Bayes AppendixD.Force
open AppendixE.End.Ref (nominal tail keep excess first_int)
set_option maxHeartbeats 1600000

/-- The incoming mean is measured after reflection. By corrected_cubic
both means include the linear term of the centered polynomial. -/
structure CubicBounds (f : Field) (z ζ : ℝ) : Prop where
  nonneg : 0 ≤ ζ
  upper : ζ ≤ f.stiffness z
  incoming : (-f.beta (-z)) * (f.skew z / f.M z) ≤ 0
  outgoing : f.beta z * (f.skew z / f.M z) ≤ ζ * f.u z

theorem CubicBounds.raw {f : Field} {z ζ : ℝ} (h : f.CubicBounds z ζ) :
    -f.beta (-z) * f.skew z ≤ 0 ∧ f.beta z * f.skew z ≤ ζ * f.P z := by
  have h₁ := h.incoming
  have h₂ := h.outgoing
  rw [← mul_div_assoc, div_le_iff₀ (f.m_pos z), zero_mul] at h₁
  rw [u, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right (f.m_pos z)] at h₂
  exact ⟨h₁, h₂⟩

variable (f : Field)

/-- Retain the improvement supplied by the quadratic term. -/
theorem full_group {z ζ : ℝ} (h : f.CubicBounds z ζ) :
    f.H z ≤ f.ctrl z + f.M z * (f.A z + f.A (-z) - f.target) -
      (f.stiffness z - ζ) * f.P z := by
  obtain ⟨hl, hr⟩ := h.raw
  have hi := f.nom_bound z (f.A (-z)) (-f.beta (-z))
  have hj := f.nom_bound z (f.A z) (f.beta z)
  have h₁ : Integrable (fun x => (x-z)^2) (f.group z) := f.int_group z (by fun_prop)
  have h₂ : Integrable (fun x => (f.v z x)^2) (f.group z) :=
    f.int_group z ((f.v_cont z).pow 2)
  have h₃ := f.int_nom z (f.A z) (f.beta z)
  have h₄ := f.int_nom z (f.A (-z)) (-f.beta (-z))
  have h₅ : Integrable (fun x => 0.04*(x-z)^2 - f.stiffness z*(f.v z x)^2) (f.group z) :=
    (h₁.const_mul _).sub (h₂.const_mul _)
  unfold H F
  simp_rw [f.neg_w]
  unfold w
  have h₈ : Integrable (fun x => 0.04*(x-z)^2-f.stiffness z*(f.v z x)^2+
      nominal (f.A z) (f.beta z) (f.u z) (f.v z x)) (f.group z) := h₅.add h₃
  have h₉ : Integrable (fun x => 0.04*(x-z)^2-f.stiffness z*(f.v z x)^2+
      nominal (f.A z) (f.beta z) (f.u z) (f.v z x) +
      nominal (f.A (-z)) (-f.beta (-z)) (f.u z) (f.v z x)) (f.group z) := h₈.add h₄
  rw [integral_sub h₉ (integrable_const _), integral_const, smul_eq_mul,
    integral_add h₈ h₄, integral_add h₅ h₃, integral_sub (h₁.const_mul _) (h₂.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold ctrl
  unfold P M at *
  linarith only [hi, hj, hl, hr]

def saving (z : ℝ) := 0.08*(f.N z-z)*(excess (f.right z)+(f.R z-(f.N z-z)/2)*tail (f.right z))

theorem split (z : ℝ) :
    f.ctrl z + keep (f.right z) z = keep (f.left z) z := by
  have hd : Disjoint (Ioc (f.left z) (f.right z)) (Ioi (f.right z)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  unfold ctrl keep group
  rw [←mul_add,←setIntegral_union hd measurableSet_Ioi (shift_int z).integrableOn
    (shift_int z).integrableOn, Ioc_union_Ioi_eq_Ioi (f.ordered z).le]

theorem saving_eq (z : ℝ) :
    keep (f.right z) z - keep (f.right z) (f.N z) = f.saving z := by
  let s := f.right z
  have he : (fun x => (x-z)^2-(x-f.N z)^2) =
      fun x => 2*(f.N z-z)*((x-s)+(f.R z-(f.N z-z)/2)) := by
    funext x
    unfold s right
    ring
  unfold keep saving excess tail
  rw [←mul_sub,←integral_sub (shift_int z).restrict (shift_int (f.N z)).restrict,he,
    integral_const_mul,integral_add (first_int s).restrict (integrable_const _),
    integral_const,smul_eq_mul, measureReal_def,Measure.restrict_apply_univ,measureReal_def]
  unfold s
  ring

theorem nonnegative_saving {z : ℝ} (h : (z + f.N z) / 2 ≤ f.right z) : 0 ≤ f.saving z := by
  have hp := f.gap_pos z
  have hq : 0 ≤ f.R z-(f.N z-z)/2 := by unfold right at h; linarith
  have he : 0 ≤ excess (f.right z) := by
    apply setIntegral_nonneg measurableSet_Ioi
    exact fun x hx => sub_nonneg.mpr (le_of_lt hx)
  have ht : 0 ≤ tail (f.right z) := measureReal_nonneg
  unfold saving
  positivity

theorem actions {z : ℝ}
    (h : (f.N (f.N z) + f.N (f.N (f.N z))) / 2 ≤ f.right (f.N (f.N z))) :
    f.ctrl (f.N z) + f.ctrl (f.N (f.N z)) + f.ctrl (f.N (f.N (f.N z))) ≤
      keep (f.right z) (f.N z) - f.saving (f.N z) := by
  have h₁ := f.split (f.N z)
  have h₂ := f.split (f.N (f.N z))
  have h₃ := f.split (f.N (f.N (f.N z)))
  rw [f.step] at h₁ h₂ h₃
  have h₄ : 0 ≤ keep (f.right (f.N (f.N (f.N z)))) (f.N (f.N (f.N z))) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  linarith only [h₁,h₂,h₃,h₄,f.nonnegative_saving h,f.saving_eq (f.N z),f.saving_eq (f.N (f.N z))]

def T (z c : ℝ) := f.ctrl z + f.M z * (f.A (-z) - f.target) + c
def V (z c : ℝ) := -f.H (f.N z) - f.H (f.N (f.N z)) - f.T (f.N (f.N (f.N z))) c
def B (z : ℝ) := f.M z * f.A z + f.M (f.N z) * f.A (-f.N z)
def E (z credit : ℝ) := -credit - f.M z * f.A z
def U (z c credit : ℝ) := f.V z c + credit - f.target * tail (f.right z)

/-- Any integrable function with nonpositive integral is allowed as the
last correction, whether or not its pointwise values have the same sign. -/
theorem terminal_integral (z : ℝ) {ψ : ℝ → ℝ} (h : Integrable ψ (f.group z)) :
    f.T z (∫ x, ψ x ∂f.group z) =
      ∫ x, 0.04*(x-z)^2 - f.target + f.A (-z) + ψ x ∂f.group z := by
  have h₁ : Integrable (fun x => (x-z)^2) (f.group z) := f.int_group z (by fun_prop)
  have h₂ : Integrable (fun x => 0.04*(x-z)^2-f.target+f.A (-z)) (f.group z) :=
    f.int_group z (by fun_prop)
  unfold T ctrl M
  rw [integral_add h₂ h, integral_add ((h₁.const_mul _).sub' (integrable_const _))
    (integrable_const _),integral_sub (h₁.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
  ring

/-- Lemma E.7. The oriented formula extends over all real z. The credit is
the integrated absent-side correction less its debit, and c is the last
group correction. The two cubic bounds may use different coefficients.
The second saving and the final nonnegative control integral are dropped. -/
theorem reference_continuation {z c ζ ξ : ℝ}
    (h₁ : f.CubicBounds (f.N z) ζ) (h₂ : f.CubicBounds (f.N (f.N z)) ξ)
    (hm : (f.N (f.N z) + f.N (f.N (f.N z))) / 2 ≤ f.right (f.N (f.N z)))
    (hc : c ≤ 0) (credit : ℝ) :
    -f.U z c credit ≤ keep (f.right z) (f.N z) +
      (f.B z + f.B (f.N z) + f.B (f.N (f.N z))) +
      f.target * tail (f.right (f.N (f.N (f.N z)))) + f.E z credit - f.saving (f.N z) -
      (f.stiffness (f.N z) - ζ) * f.P (f.N z) := by
  have hp : 0 ≤ f.P (f.N (f.N z)) := integral_nonneg (fun _ => sq_nonneg _)
  have hv := (f.full_group h₂).trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h₂.upper) hp))
  have h₃ := f.mass_next z
  have h₄ := f.mass_next (f.N z)
  have h₅ := f.mass_next (f.N (f.N z))
  unfold U V T B E
  linarith only [hc,f.full_group h₁,hv,f.actions hm,congrArg (f.target * ·) h₃,
    congrArg (f.target * ·) h₄,congrArg (f.target * ·) h₅]

#print axioms terminal_integral
#print axioms reference_continuation
end WitsExt.Continuation.Field
