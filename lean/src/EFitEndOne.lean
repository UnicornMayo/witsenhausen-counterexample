import EFitLocal
import DRefit

/-! Directed terminal share using the actual unnormalized end group.
Capping any estimator at that group's fitted value recovers exactly this
share on the end group. -/
noncomputable section
namespace AppendixE.Fit
open Real Set MeasureTheory AppendixA AppendixD AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 2800000
set_option maxRecDepth 6200

abbrev region (p q : ℝ) := source.restrict (Icc p q)

def capAt (S g : ℝ → ℝ) (p q y : ℝ) := min (g y) (mean (region p q) S y)
def residue (S g : ℝ → ℝ) (p q y : ℝ) :=
  den (region p q) S y * max (g y-mean (region p q) S y) 0 ^ 2
def share (S g : ℝ → ℝ) (p q : ℝ) := ∫ y, residue S g p q y

variable {S g : ℝ → ℝ} {p q a : ℝ}

theorem region_pos (h : p < q) : 0 < region p q univ := by
  rw [region,Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr (group_positive h)

theorem end_bounds (hs : Monotone S) (h : p < q) (y : ℝ) :
    mean (region p q) S y ∈ Icc (S p) (S q) := by
  have ht := ae_restrict_mem (μ:=source) (measurableSet_Icc (a:=p) (b:=q))
  exact ⟨le_mean (region_pos h) hs.measurable (ht.mono fun _ hx => hs hx.1) y,
    mean_le (region_pos h) hs.measurable (ht.mono fun _ hx => hs hx.2) y⟩

theorem cap_est (hs : Monotone S) (hg : Estimator g) (h : p < q) :
    Estimator (capAt S g p q) := by
  obtain ⟨hm,c,hc,hg⟩ := hg
  refine ⟨hm.min (mean_meas (region_pos h) hs.measurable),c+|S p|+|S q|,by positivity,fun y => ?_⟩
  have ht := end_bounds hs h y
  unfold capAt
  rcases _root_.le_total (g y) (mean (region p q) S y) with hv|hv
  · rw [min_eq_left hv]
    exact (hg _).trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg (S p),abs_nonneg (S q)]) (by positivity))
  rw [min_eq_right hv]
  apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ c+|S p|+|S q| by positivity)
    (by linarith only [abs_nonneg y]) : c+|S p|+|S q| ≤ (c+|S p|+|S q|)*(1+|y|))
  exact abs_le.mpr ⟨by linarith only [hc,neg_le_abs (S p),ht.1,abs_nonneg (S q)],
    by linarith only [hc,le_abs_self (S q),ht.2,abs_nonneg (S p)]⟩

theorem integrable_cost_on (hs : Monotone S) (hg : Estimator g) (p q : ℝ) :
    IntegrableOn (fun x => cost g x (S x)) (Icc p q) source ∧
    IntegrableOn (fun x => risk g (S x)) (Icc p q) source := by
  have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr fun x =>
    (hg.risk_diff x).continuousAt
  have haux (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn (fun x => f (x,S x)) (Icc p q) source := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=p) (b:=q) |>.prod
      (isCompact_Icc (a:=S p) (b:=S q))).exists_bound_of_continuousOn hf.continuousOn
    refine (integrable_const C).mono' (hf.measurable.comp
      (measurable_id.prodMk hs.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=source) measurableSet_Icc] with x hx
    exact hC (x,S x) ⟨hx,hs hx.1,hs hx.2⟩
  exact ⟨haux (fun x => cost g x.1 x.2) (by unfold cost;fun_prop),haux (fun x => risk g x.2)
    (by fun_prop)⟩

theorem joint_end (hs : Monotone S) (hg : Estimator g) (p q : ℝ) :
    joint (region p q) S g :=
  joint_of hs.measurable hg.measurable (.of_forall fun _ => hg.int_risk _)
    (integrable_cost_on hs hg p q).2

theorem residue_nonneg (S g : ℝ → ℝ) (p q y : ℝ) : 0 ≤ residue S g p q y :=
  mul_nonneg (integral_nonneg fun x => (lk_pos S y x).le) (sq_nonneg _)

theorem share_nonneg (S g : ℝ → ℝ) (p q : ℝ) : 0 ≤ share S g p q :=
  integral_nonneg (residue_nonneg _ _ _ _)

theorem terminal_identity (hs : Monotone S) (hg : Estimator g) (h : p < q) :
    Integrable (residue S g p q) volume ∧
    (∫ x in Icc p q, cost (capAt S g p q) x (S x) ∂source) + share S g p q =
      (∫ x in Icc p q, cost g x (S x) ∂source) := by
  let f := capAt S g p q
  have hf := cap_est hs hg h
  have hg' := joint_end hs hg p q
  have hf' := joint_end hs hf p q
  have hi : Integrable (loss (region p q) S g) volume := Integrable.integral_prod_right hg'
  have hj : Integrable (loss (region p q) S f) volume := Integrable.integral_prod_right hf'
  have he : residue S g p q =ᵐ[volume] (loss (region p q) S g - loss (region p q) S f) := by
    unfold joint at hg'
    filter_upwards [hg'.prod_left_ae] with y hy
    have hh := (change_estimator (region_pos h) hs.measurable hy f).2
    rw [Pi.sub_apply,hh]
    simp only [residue,f,capAt]
    rcases _root_.le_total (g y) (mean (region p q) S y) with hy|hy
    · rw [min_eq_left hy,max_eq_right (sub_nonpos.mpr hy)];ring
    rw [min_eq_right hy,max_eq_left (sub_nonneg.mpr hy)];ring
  refine ⟨(hi.sub hj).congr he.symm,?_⟩
  rw [share,integral_congr_ae he,integral_sub' hi hj,←hg'.fubini,←hf'.fubini]
  have hi₁ := (integrable_cost_on hs hg p q).1
  have hi₂ := (integrable_cost_on hs hf p q).1
  have hc : (∫ x in Icc p q, cost g x (S x) ∂source) -
      (∫ x in Icc p q, cost f x (S x) ∂source) =
      (∫ x, risk g (S x) ∂region p q) - (∫ x, risk f (S x) ∂region p q) := by
    rw [←integral_sub hi₁ hi₂,←integral_sub hg'.risk_int hf'.risk_int]
    exact integral_congr_ae (.of_forall fun x => by dsimp only [cost];ring)
  rw [←hc,add_sub_cancel]

#print axioms terminal_identity
end AppendixE.Fit
