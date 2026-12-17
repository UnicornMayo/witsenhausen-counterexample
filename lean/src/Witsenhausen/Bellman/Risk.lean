import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A common estimator on consecutive sites

The density here already includes any observation mask. Integrability is only
assumed at the target in question. In particular, projecting the estimator and
splitting its risk do not require a moment condition at a different target.
-/

noncomputable section
open MeasureTheory
namespace Bellman

def risk (g ℓ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ y, (g y - z)^2 * ℓ y

structure RiskOK (g ℓ : ℝ → ℝ) (z : ℝ) : Prop where
  estimator : Measurable g
  density : Measurable ℓ
  nonneg : ∀ y, 0 ≤ ℓ y
  finite : Integrable (fun y => (g y - z)^2 * ℓ y)

variable {g f ℓ ℓ' : ℝ → ℝ} {z s u v w w' ξ : ℝ}

theorem risk_nonneg (hz : RiskOK g ℓ z) : 0 ≤ risk g ℓ z :=
  integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hz.nonneg y)

/-- A pointwise reduction of squared error preserves finiteness of risk. -/
theorem RiskOK.reduce (hz : RiskOK g ℓ z) (hf : Measurable f)
    (hle : ∀ y, (f y - z)^2 ≤ (g y - z)^2) :
    RiskOK f ℓ z ∧ risk f ℓ z ≤ risk g ℓ z := by
  have hdom : ∀ y, (f y - z)^2 * ℓ y ≤ (g y - z)^2 * ℓ y :=
    fun y => mul_le_mul_of_nonneg_right (hle y) (hz.nonneg y)
  have hi : Integrable (fun y => (f y - z)^2 * ℓ y) :=
    hz.finite.mono_nonneg
      ((((hf.sub measurable_const).pow_const (2 : ℕ)).mul hz.density).aestronglyMeasurable)
      (.of_forall fun y => mul_nonneg (sq_nonneg _) (hz.nonneg y)) (.of_forall hdom)
  exact ⟨⟨hf, hz.density, hz.nonneg, hi⟩, integral_mono hi hz.finite hdom⟩

/-- Only estimates g(y) below the site can contribute to its left-hand debit. -/
def leftDebit (g ℓ : ℝ → ℝ) (z w : ℝ) : ℝ :=
  w * risk (fun y => min z (g y)) ℓ z

def rightDebit (g ℓ : ℝ → ℝ) (z w : ℝ) : ℝ :=
  w * risk (fun y => max z (g y)) ℓ z

private theorem split_sq (z a : ℝ) :
    (min z a - z)^2 + (max z a - z)^2 = (a - z)^2 := by
  rcases le_total z a with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h]

theorem RiskOK.left (hz : RiskOK g ℓ z) : RiskOK (fun y => min z (g y)) ℓ z := by
  refine (hz.reduce (measurable_const.min hz.estimator) (fun y => ?_)).1
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (split_sq z (g y))

theorem RiskOK.right (hz : RiskOK g ℓ z) : RiskOK (fun y => max z (g y)) ℓ z := by
  refine (hz.reduce (measurable_const.max hz.estimator) (fun y => ?_)).1
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (split_sq z (g y))

theorem leftDebit_nonneg (hz : RiskOK g ℓ z) (hw : 0 ≤ w) :
    0 ≤ leftDebit g ℓ z w := mul_nonneg hw (risk_nonneg hz.left)

theorem rightDebit_nonneg (hz : RiskOK g ℓ z) (hw : 0 ≤ w) :
    0 ≤ rightDebit g ℓ z w := mul_nonneg hw (risk_nonneg hz.right)

theorem debits_eq (hz : RiskOK g ℓ z) (w : ℝ) :
    leftDebit g ℓ z w + rightDebit g ℓ z w = w * risk g ℓ z := by
  unfold leftDebit rightDebit risk
  rw [← mul_add, ← integral_add hz.left.finite hz.right.finite]
  simp only [← add_mul, split_sq]

theorem debits_le (hz : RiskOK g ℓ z) (hw : 0 ≤ w) (hξ : risk g ℓ z ≤ ξ) :
    leftDebit g ℓ z w + rightDebit g ℓ z w ≤ w * ξ :=
  (debits_eq hz w).trans_le (mul_le_mul_of_nonneg_left hξ hw)

/-- Clip to the segment between two actions, in either order. -/
def project (g : ℝ → ℝ) (s u y : ℝ) : ℝ :=
  max (min s u) (min (max s u) (g y))

def projectedRisk (g ℓ : ℝ → ℝ) (s u : ℝ) : ℝ := risk (project g s u) ℓ s

theorem project_comm (g : ℝ → ℝ) (s u : ℝ) : project g s u = project g u s := by
  funext y
  rw [project, project, min_comm s u, max_comm s u]

theorem measurable_project (hg : Measurable g) (s u : ℝ) : Measurable (project g s u) :=
  measurable_const.max (measurable_const.min hg)

private theorem project_left (hs : RiskOK g ℓ s) (hus : u ≤ s) :
    RiskOK (project g s u) ℓ s ∧
      projectedRisk g ℓ s u ≤ risk (fun y => min s (g y)) ℓ s := by
  refine hs.left.reduce (measurable_project hs.estimator s u) (fun y => ?_)
  rw [project, min_eq_right hus, max_eq_left hus, sq_le_sq,
    abs_of_nonpos (sub_nonpos.mpr (max_le hus (min_le_left _ _))),
    abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
  exact neg_le_neg (sub_le_sub (le_max_right _ _) le_rfl)

private theorem project_right (hs : RiskOK g ℓ s) (hsv : s ≤ v) :
    RiskOK (project g s v) ℓ s ∧
      projectedRisk g ℓ s v ≤ risk (fun y => max s (g y)) ℓ s := by
  refine hs.right.reduce (measurable_project hs.estimator s v) (fun y => ?_)
  rw [project, min_eq_left hsv, max_eq_right hsv]
  exact (sq_le_sq₀ (sub_nonneg.mpr (le_max_left _ _))
    (sub_nonneg.mpr (le_max_left _ _))).2
      (sub_le_sub (max_le_max le_rfl (min_le_right _ _)) le_rfl)

theorem RiskOK.project (hs : RiskOK g ℓ s) (u : ℝ) : RiskOK (Bellman.project g s u) ℓ s := by
  rcases le_total u s with h | h
  · exact (project_left hs h).1
  · exact (project_right hs h).1

theorem projectedRisk_nonneg (hs : RiskOK g ℓ s) (u : ℝ) :
    0 ≤ projectedRisk g ℓ s u := risk_nonneg (hs.project u)

/-- At a shared target, the two projections charge disjoint errors. -/
theorem projectedRisk_add_le (hs : RiskOK g ℓ s) (hus : u ≤ s) (hsv : s ≤ v) :
    projectedRisk g ℓ s u + projectedRisk g ℓ s v ≤ risk g ℓ s := by
  have h := debits_eq hs 1
  simp only [leftDebit, rightDebit, one_mul] at h
  exact (add_le_add (project_left hs hus).2 (project_right hs hsv).2).trans_eq h

theorem projectedRisk_le (hs : RiskOK g ℓ s) (u : ℝ) : projectedRisk g ℓ s u ≤ risk g ℓ s := by
  rcases le_total u s with h | h
  · exact (le_add_of_nonneg_right (projectedRisk_nonneg hs s)).trans
      (projectedRisk_add_le hs h le_rfl)
  · exact (le_add_of_nonneg_left (projectedRisk_nonneg hs s)).trans
      (projectedRisk_add_le hs le_rfl h)

/-- The price in the edge term of the continuous Bellman comparison.
Real division assigns value zero where both weighted densities vanish. -/
def binaryPrice (ℓ ℓ' : ℝ → ℝ) (u v w w' : ℝ) : ℝ :=
  (v - u)^2 * ∫ y, (w * ℓ y) * (w' * ℓ' y) / (w * ℓ y + w' * ℓ' y)

theorem binaryPrice_nonneg (hl : ∀ y, 0 ≤ ℓ y) (hr : ∀ y, 0 ≤ ℓ' y)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (u v : ℝ) : 0 ≤ binaryPrice ℓ ℓ' u v w w' := by
  refine mul_nonneg (sq_nonneg _) (integral_nonneg fun y => ?_)
  have h := mul_nonneg hw (hl y)
  have h' := mul_nonneg hw' (hr y)
  exact div_nonneg (mul_nonneg h h') (add_nonneg h h')

/-- Completion of squares also in the case of a zero denominator. -/
theorem binary_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v t : ℝ) :
    a * (t-u)^2 + b * (t-v)^2 =
    (v-u)^2 * (a*b / (a+b)) + (a+b) * (t - (a*u+b*v)/(a+b))^2 := by
  by_cases h : a+b = 0
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    simp [h₁, h₂]
  field_simp
  ring

def binaryEstimator (ℓ ℓ' : ℝ → ℝ) (u v w w' y : ℝ) : ℝ :=
  (w * ℓ y * u + w' * ℓ' y * v) / (w * ℓ y + w' * ℓ' y)

def binaryCost (g ℓ ℓ' : ℝ → ℝ) (u v w w' y : ℝ) : ℝ :=
  w * ((g y - u)^2 * ℓ y) + w' * ((g y - v)^2 * ℓ' y)

theorem measurable_binaryEstimator (hl : Measurable ℓ) (hr : Measurable ℓ') (u v w w' : ℝ) :
    Measurable (binaryEstimator ℓ ℓ' u v w w') := by
  have h : Measurable (fun y => w * ℓ y) := measurable_const.mul hl
  have h' : Measurable (fun y => w' * ℓ' y) := measurable_const.mul hr
  exact ((h.mul measurable_const).add (h'.mul measurable_const)).div (h.add h')

theorem binaryCost_eq (hu : RiskOK g ℓ u) (hv : RiskOK g ℓ' v) (w w' : ℝ) :
    (∫ y, binaryCost g ℓ ℓ' u v w w' y) = w * risk g ℓ u + w' * risk g ℓ' v := by
  unfold binaryCost risk
  rw [integral_add (hu.finite.const_mul w) (hv.finite.const_mul w'), integral_const_mul,
    integral_const_mul]

theorem binaryCost_minimum (hl : ∀ y, 0 ≤ ℓ y) (hr : ∀ y, 0 ≤ ℓ' y)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (g : ℝ → ℝ) (u v y : ℝ) :
    binaryCost (binaryEstimator ℓ ℓ' u v w w') ℓ ℓ' u v w w' y =
      (v-u)^2 * ((w * ℓ y) * (w' * ℓ' y) / (w * ℓ y + w' * ℓ' y)) ∧
    binaryCost (binaryEstimator ℓ ℓ' u v w w') ℓ ℓ' u v w w' y ≤
      binaryCost g ℓ ℓ' u v w w' y := by
  have ha := mul_nonneg hw (hl y)
  have hb := mul_nonneg hw' (hr y)
  have hid (f : ℝ → ℝ) :
      binaryCost f ℓ ℓ' u v w w' y =
        (v-u)^2 * ((w * ℓ y) * (w' * ℓ' y) / (w * ℓ y + w' * ℓ' y)) +
          (w * ℓ y + w' * ℓ' y) * (f y - binaryEstimator ℓ ℓ' u v w w' y)^2 := by
    unfold binaryEstimator binaryCost
    rw [← binary_square ha hb u v (f y)]
    ring
  rw [hid, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, hid]
  exact ⟨rfl, le_add_of_nonneg_right (mul_nonneg (add_nonneg ha hb) (sq_nonneg _))⟩

private theorem binary_min_integrable (hu : RiskOK g ℓ u) (hv : RiskOK g ℓ' v)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    Integrable (binaryCost (binaryEstimator ℓ ℓ' u v w w') ℓ ℓ' u v w w') := by
  have hm := measurable_binaryEstimator hu.density hv.density u v w w'
  have h : Integrable (binaryCost g ℓ ℓ' u v w w') :=
    (hu.finite.const_mul w).add (hv.finite.const_mul w')
  refine h.mono_nonneg ?_ ?_ (.of_forall fun y =>
    (binaryCost_minimum hu.nonneg hv.nonneg hw hw' g u v y).2)
  · unfold binaryCost
    exact ((measurable_const.mul (((hm.sub measurable_const).pow_const
      (2 : ℕ)).mul hu.density)).add (measurable_const.mul
        (((hm.sub measurable_const).pow_const (2 : ℕ)).mul hv.density))).aestronglyMeasurable
  · exact .of_forall fun y => add_nonneg
      (mul_nonneg hw (mul_nonneg (sq_nonneg _) (hu.nonneg y)))
      (mul_nonneg hw' (mul_nonneg (sq_nonneg _) (hv.nonneg y)))

/-- The price is attained, even if either weight is zero. The domain uses
integrability of the weighted objective, so it also allows densities with
infinite total mass at a zero-weight endpoint. -/
theorem binaryPrice_isLeast (hu : RiskOK g ℓ u) (hv : RiskOK g ℓ' v)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    IsLeast {r : ℝ | ∃ f : ℝ → ℝ, Measurable f ∧ Integrable (binaryCost f ℓ ℓ' u v w w') ∧
      (∫ y, binaryCost f ℓ ℓ' u v w w' y) = r} (binaryPrice ℓ ℓ' u v w w') := by
  have hi := binary_min_integrable hu hv hw hw'
  have he : (∫ y, binaryCost (binaryEstimator ℓ ℓ' u v w w') ℓ ℓ' u v w w' y) =
      binaryPrice ℓ ℓ' u v w w' := by
    unfold binaryPrice
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y =>
      (binaryCost_minimum hu.nonneg hv.nonneg hw hw' g u v y).1)
  refine ⟨⟨_, measurable_binaryEstimator hu.density hv.density u v w w', hi, he⟩, ?_⟩
  rintro _ ⟨f, _, hf, rfl⟩
  rw [← he]
  exact integral_mono hi hf fun y => (binaryCost_minimum hu.nonneg hv.nonneg hw hw' f u v y).2

theorem binaryPrice_le_risk (hu : RiskOK g ℓ u) (hv : RiskOK g ℓ' v)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    binaryPrice ℓ ℓ' u v w w' ≤ w * risk g ℓ u + w' * risk g ℓ' v :=
  (binaryPrice_isLeast hu hv hw hw').2
    ⟨g, hu.estimator, (hu.finite.const_mul w).add (hv.finite.const_mul w'),
      binaryCost_eq hu hv w w'⟩

/-- The same projected estimator works at both endpoints. Its two risks
are bounded by the facing one-sided debits at the sites. -/
theorem binaryPrice_le (hu : RiskOK g ℓ u) (hv : RiskOK g ℓ' v) (huv : u ≤ v)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    binaryPrice ℓ ℓ' u v w w' ≤ rightDebit g ℓ u w + leftDebit g ℓ' v w' := by
  have hl := project_right hu huv
  have hr := project_left hv huv
  unfold projectedRisk at hr
  rw [project_comm g v u] at hr
  exact (binaryPrice_le_risk hl.1 hr.1 hw hw').trans
    (add_le_add (mul_le_mul_of_nonneg_left hl.2 hw) (mul_le_mul_of_nonneg_left hr.2 hw'))

end Bellman
