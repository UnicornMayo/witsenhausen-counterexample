import ESpaceHazard
import ESpaceViolation
import ESpaceFubini

/-! Restricted joint measures for adjacent groups. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory ProbabilityTheory AppendixA AppendixD Bayes Force NormalTail
set_option maxHeartbeats 2200000

abbrev slab (p q : ℝ) := source.restrict (Ico p q)
def M (p q : ℝ) := G p-G q
variable {S g : ℝ → ℝ} {m b p q r z w : ℝ}

theorem left_split (h : p ≤ q) : left p + slab p q = left q := by
  rw [left,slab,left,←Measure.restrict_union (by
    exact Set.disjoint_left.mpr fun x hx hy => (not_lt.mpr hy.1) hx) measurableSet_Ico]
  congr 1
  ext x
  simp only [mem_union,mem_Iio,mem_Ico]
  grind

theorem right_split (h : p ≤ q) : slab p q + right q = right p := by
  rw [right,slab,right,←Measure.restrict_union (by
    exact Set.disjoint_left.mpr fun x hx hy => (not_lt.mpr hy) hx.2) measurableSet_Ici]
  congr 1
  ext x
  simp only [mem_union,mem_Ici,mem_Ico]
  grind

theorem slab_mass (h : p ≤ q) : (slab p q).real univ = M p q := by
  rw [M,←G_mass,←G_mass q,←right_split h,measureReal_add_apply]
  ring

theorem slab_law (h : p < q) : slab p q = source (Icc p q) • group p q := by
  have he : source ≪ volume := gaussianReal_absolutelyContinuous _ (by norm_num)
  rw [slab,Measure.restrict_congr_set (he.ae_le Ico_ae_eq_Icc), group, ProbabilityTheory.cond,
    smul_smul,ENNReal.mul_inv_cancel (group_positive h) (measure_ne_top _ _),one_smul]

theorem M_pos (h : p < q) : 0 < M p q := by
  rw [←slab_mass h.le,slab_law h,measureReal_def,Measure.smul_apply,smul_eq_mul,
    (group_prob h).measure_univ,mul_one]
  exact ENNReal.toReal_pos (group_positive h) (measure_ne_top _ _)

theorem G_anti : Antitone G := by
  intro p q h
  rcases h.eq_or_lt with he|he
  · exact he ▸ le_rfl
  exact (sub_pos.mp (M_pos he)).le

theorem slab_integral (h : p < q) (f : ℝ → ℝ) :
    (∫ x, f x ∂slab p q) = M p q * (∫ x, f x ∂group p q) := by
  let _ := group_prob h
  rw [←slab_mass h.le,slab_law h,integral_smul_measure,smul_eq_mul,measureReal_def,
    Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]

theorem slab_mean (a : Retained S g m p q z) :
    (∫ x, S x ∂slab p q) = M p q*z := by
  rw [slab_integral (a.seg.left.trans a.seg.right),a.mean,groupMean]

theorem state_first (x : ℝ) : (∫ t, t ∂right x) = 25*gamma x := by
  have ht := tail_int (x/5) (fun t => t)
  rw [show 5*(x/5)=x by ring] at ht
  rw [ht,gamma,←normal_phi,←(moments (x/5)).1]
  simp only [raw,pow_one,mul_assoc,integral_const_mul]
  ring

theorem action_int (h : Response S g) : Integrable S source := by
  apply (quartic_int h 1).mono' h.fit.measurable.aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg ((S x)^2),sq_nonneg (S x-1),sq_nonneg (S x+1)]
#print axioms slab_mean
end AppendixE.Space
