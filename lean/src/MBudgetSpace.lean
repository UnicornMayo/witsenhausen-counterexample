import MBudgetBase
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}

def weighted (u : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (u y))
abbrev Space (l : ι → ℝ → ℝ) := Lp ℝ 2 (ν l)

theorem weighted_int {u : ℝ → ℝ} (hu : Integrable u) (hp : ∀ y, 0 ≤ u y) (g : ℝ → ℝ) :
    Integrable g (weighted u) ↔ Integrable (fun y => u y * g y) := by
  unfold weighted
  rw [integrable_withDensity_iff_integrable_smul₀' hu.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem weighted_eq {u : ℝ → ℝ} (hu : Integrable u) (hp : ∀ y, 0 ≤ u y) (g : ℝ → ℝ) :
    (∫ y, g y ∂weighted u) = ∫ y, u y * g y := by
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul₀ hu.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem lp_sq {μ : Measure ℝ} (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ y, (f y)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

namespace Data
variable (d : Data l h)
include d
theorem le (i : ι) : weighted (l i) ≤ ν l := by
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro y
  exact ENNReal.ofReal_le_ofReal <| single_le_sum (f := fun j => l j y)
    (fun j _ => d.pos j y) (mem_univ i)

theorem total_pos (y : ℝ) : 0 ≤ total l y := sum_nonneg fun i _ => d.pos i y

theorem total_int : Integrable (total l) := integrable_finsetSum univ fun i _ => d.int i

theorem int_sq (i : ι) {g : ℝ → ℝ} (hg : MemLp g 2 (ν l)) :
    Integrable (fun y => l i y * (g y)^2) :=
  (weighted_int (d.int i) (d.pos i) _).mp (hg.mono_measure (d.le i)).integrable_sq

theorem int_err (i : ι) {g : ℝ → ℝ} (hg : MemLp g 2 (ν l)) :
    Integrable (err l h i g) := d.int_sq i (hg.sub (d.sq i))

theorem risk_eq (i : ι) (g : ℝ → ℝ) :
    risk l h i g = ∫ y, (g y - h i y)^2 ∂weighted (l i) :=
  (weighted_eq (d.int i) (d.pos i) (fun y => (g y - h i y)^2)).symm

theorem risk_congr (i : ι) {g g' : ℝ → ℝ} (he : g =ᵐ[ν l] g') :
    risk l h i g = risk l h i g' := by
  rw [d.risk_eq, d.risk_eq]
  apply integral_congr_ae
  filter_upwards [(Measure.absolutelyContinuous_of_le (d.le i)).ae_eq he] with y hy
  rw [hy]

def res (i : ι) : Space l →L[ℝ] Lp ℝ 2 (weighted (l i)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using d.le i)

theorem res_ae (i : ι) (g : Space l) : (d.res i g : ℝ → ℝ) =ᵐ[weighted (l i)] g :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem distance (i : ι) (g : Space l) :
    risk l h i g = ‖d.res i g - d.res i ((d.sq i).toLp (h i))‖^2 := by
  rw [d.risk_eq, lp_sq]
  apply integral_congr_ae
  have hc := (Measure.absolutelyContinuous_of_le (d.le i)).ae_eq (d.sq i).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (d.res i g) (d.res i ((d.sq i).toLp (h i))), d.res_ae i g,
    (d.res_ae i _).trans hc] with y hsub hg hh
  simp only [hsub, Pi.sub_apply, hg, hh]

theorem norm_eq (g : Space l) :
    ‖g‖^2 = ∑ i, ∫ y, l i y * (g y)^2 := by
  rw [lp_sq, ← integral_finsetSum univ (fun i _ => d.int_sq i (Lp.memLp g))]
  change (∫ y, (g y)^2 ∂weighted (total l)) = _
  rw [weighted_eq d.total_int d.total_pos]
  simp only [total,sum_mul]
end Data
end MainPaper.Budget
