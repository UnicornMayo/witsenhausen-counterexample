import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Appendix E.5, the centered linear predictor

The finite measure can be the Gaussian restricted to a reference interval.
The mean condition is written without dividing by its mass. All integrability
claims follow from square integrability. The last theorem treats the failure
of minimization for nonpositive stiffness and a nonconstant state.
-/

noncomputable section
namespace WitsExt.Predictor
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X h : Ω → ℝ} {a D z b : ℝ}

/-- The cost in the reference interval before minimizing over offsets. -/
def cost (μ : Measure Ω) (X : Ω → ℝ) (a D z : ℝ) (h : Ω → ℝ) : ℝ :=
  ∫ x, D * (h x)^2 - 2*a * ((X x - z) * h x) ∂μ

def centered (μ : Measure Ω) (h : Ω → ℝ) : Prop :=
  MemLp h 2 μ ∧ (∫ x, h x ∂μ) = 0

def line (X : Ω → ℝ) (b k : ℝ) : Ω → ℝ := fun x => k * (X x - b)

variable [IsFiniteMeasure μ]

theorem line_centered (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = μ.real Set.univ * b)
    (k : ℝ) : centered μ (line X b k) := by
  refine ⟨(hX.sub (memLp_const b)).const_mul k, ?_⟩
  unfold line
  rw [integral_const_mul, integral_sub (hX.integrable (by norm_num)) (integrable_const _),
    integral_const, smul_eq_mul, hb, sub_self, mul_zero]

theorem cost_integrable (hX : MemLp X 2 μ) (hh : MemLp h 2 μ) (a D z : ℝ) :
    Integrable (fun x => D * (h x)^2 - 2*a * ((X x - z) * h x)) μ :=
  (hh.integrable_sq.const_mul D).sub
    (((hX.sub (memLp_const z)).integrable_mul hh).const_mul _)

/-- The offset constraint makes the choice of origin immaterial. -/
theorem recenter (hX : MemLp X 2 μ) (hh : centered μ h) (a D z b : ℝ) :
    cost μ X a D z h = cost μ X a D b h := by
  have eq : (fun x => D * (h x)^2 - 2*a * ((X x - z) * h x)) =
      (fun x => D * (h x)^2 - 2*a * ((X x - b) * h x) + (2*a*(z-b)) * h x) := by
    funext x
    ring
  unfold cost
  rw [eq, integral_add (cost_integrable hX hh.1 a D b)
    ((hh.1.integrable (by norm_num)).const_mul _), integral_const_mul, hh.2,
    mul_zero, add_zero]

/-- Exact quadratic remainder, with no normalization of the group mass. -/
theorem excess (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = μ.real Set.univ * b)
    (hh : centered μ h) (hD : 0 < D) (a z : ℝ) :
    cost μ X a D z h - cost μ X a D z (line X b (a/D)) =
      D * ∫ x, (h x - line X b (a/D) x)^2 ∂μ := by
  have hp := line_centered hX hb (a/D)
  rw [recenter hX hh a D z b, recenter hX hp a D z b]
  unfold cost
  rw [← integral_sub (cost_integrable hX hh.1 a D b) (cost_integrable hX hp.1 a D b),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  unfold line
  field_simp
  ring

theorem minimizes (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = μ.real Set.univ * b)
    (hD : 0 < D) (a z : ℝ) :
    centered μ (line X b (a/D)) ∧
    IsMinOn (cost μ X a D z) {h | centered μ h} (line X b (a/D)) := by
  refine ⟨line_centered hX hb _, ?_⟩
  intro h hh
  change centered μ h at hh
  change cost μ X a D z (line X b (a/D)) ≤ cost μ X a D z h
  apply sub_nonneg.mp
  rw [excess hX hb hh hD]
  exact mul_nonneg hD.le (integral_nonneg fun _ => sq_nonneg _)

theorem unique_ae (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = μ.real Set.univ * b)
    (hh : centered μ h) (hD : 0 < D)
    (heq : cost μ X a D z h = cost μ X a D z (line X b (a/D))) :
    h =ᵐ[μ] line X b (a/D) := by
  have h0 := excess hX hb hh hD a z
  rw [heq, sub_self] at h0
  have hp := line_centered hX hb (a/D)
  have hs : Integrable (fun x => (h x - line X b (a/D) x)^2) μ :=
    (hh.1.sub hp.1).integrable_sq
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sq_nonneg _) hs).mp
    ((mul_eq_zero.mp h0.symm).resolve_left hD.ne')
  exact he.mono fun x hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Every slope can be tested on the same centered state. -/
theorem line_cost (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = μ.real Set.univ * b)
    (a D z t : ℝ) : cost μ X a D z (line X b t) =
      (D*t^2 - 2*a*t) * ∫ x, (X x - b)^2 ∂μ := by
  rw [recenter hX (line_centered hX hb t) a D z b]
  unfold cost
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  unfold line
  ring

/-- For positive action weight and nonzero state variance the cost is
unbounded below when D ≤ 0, including the zero stiffness case. -/
theorem unbounded_below (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = μ.real Set.univ * b)
    (hv : 0 < ∫ x, (X x - b)^2 ∂μ) (ha : 0 < a) (hD : D ≤ 0) (z M : ℝ) :
    ∃ h, centered μ h ∧ cost μ X a D z h < M := by
  let V := ∫ x, (X x - b)^2 ∂μ
  have hV : 0 < V := hv
  let t := (|M| + 1) / (2*a*V)
  refine ⟨line X b t, line_centered hX hb t, ?_⟩
  rw [line_cost hX hb, sub_mul]
  have he : 2*a*t*V = |M|+1 := by
    unfold t
    field_simp
  have hn : D*t^2*V ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hD (sq_nonneg _)) hV.le
  change D*t^2*V - 2*a*t*V < M
  rw [he]
  linarith [neg_le_abs M]

end WitsExt.Predictor

