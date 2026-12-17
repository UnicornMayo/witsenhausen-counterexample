import EFitPairBudget
import EComplete

/-! Splitting state integrals along an outward list of actual groups.
All endpoints have zero mass. Reflection applies to both the sender and
receiver in the left-hand orientation. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixA AppendixD Fit Price
set_option maxHeartbeats 1900000

variable {S g f : ℝ → ℝ} {p q z m r : ℝ} {l : List Edge}

def part (p q : ℝ) (f : ℝ → ℝ) := ∫ x in Icc p q, f x ∂Bayes.source
def costPart (S f : ℝ → ℝ) (p q : ℝ) := part p q fun x => cost f x (S x)
def paidPart (S : ℝ → ℝ) (p q : ℝ) (a : Local) := part p q fun x => a.paid x (S x)
def paidRun (S : ℝ → ℝ) (p q z : ℝ) (l : List Edge) (b : Side) :=
  part p q fun x => (scan x l z b).paid x (S x)

theorem part_open (f : ℝ → ℝ) (p q : ℝ) :
    part p q f = ∫ x in Ioo p q, f x ∂Bayes.source := by
  have ha : Bayes.source ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
  exact setIntegral_congr_set (Filter.EventuallyEq.symm (Ioo_ae_eq_Icc.filter_mono ha.ae_le))

theorem join (hp : p ≤ q) (hq : q ≤ r)
    (hi : ∀ x y, IntegrableOn f (Icc x y) Bayes.source) :
    part p q f + part q r f = part p r f := by
  have ha : Bayes.source ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
  have he (a b : ℝ) (h : a ≤ b) : part a b f = ∫ x in a..b, f x ∂Bayes.source := by
    rw [intervalIntegral.integral_of_le h]
    exact setIntegral_congr_set (Filter.EventuallyEq.symm (Ioc_ae_eq_Icc.filter_mono ha.ae_le))
  rw [he _ _ hp,he _ _ hq,he _ _ (hp.trans hq)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr ((hi p q).mono_set Ioc_subset_Icc_self))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq).mpr ((hi q r).mono_set Ioc_subset_Icc_self))

theorem same (h : ∀ x ∈ Ioo p q, f x = g x) : part p q f = part p q g := by
  rw [part_open,part_open]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem reflect_part (p q : ℝ) (hp : p < q) (f : ℝ → ℝ) :
    part (-q) (-p) f = part p q (fun x => f (-x)) := by
  rw [part,part,restrict_eq (neg_lt_neg hp),restrict_eq hp,← scaled (neg_lt_neg hp),
    ← scaled hp,Band.mass_refl,mirror_group_integral]

theorem cost_refl (S f : ℝ → ℝ) (hp : p < q) :
    costPart S f (-q) (-p) = costPart (reflect S) (reflect f) p q := by
  unfold costPart
  rw [reflect_part _ _ hp]
  exact same fun x _ => (mirror_cost _ _ x).symm

theorem cost_join (hs : Monotone S) (hf : Estimator f) (hp : p ≤ q) (hq : q ≤ r) :
    costPart S f p q + costPart S f q r = costPart S f p r := by
  refine join hp hq (fun a b => ?_)
  let F (y : ℝ × ℝ) := cost f y.1 y.2
  have hv : Continuous (risk f) := continuous_iff_continuousAt.mpr
    fun y => (hf.risk_diff y).continuousAt
  have hc : Continuous F := by
    unfold F cost
    exact Continuous.add (by fun_prop) (hv.comp continuous_snd)
  have hm := hc.measurable.comp (measurable_id.prodMk hs.measurable)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=a) (b:=b) |>.prod
    (isCompact_Icc (a:=S a) (b:=S b))).exists_bound_of_continuousOn hc.continuousOn
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=Bayes.source) measurableSet_Icc] with x hx
  exact hC (x,S x) ⟨hx,hs hx.1,hs hx.2⟩

theorem paid_nil (S : ℝ → ℝ) (p q z : ℝ) (b : Side) :
    paidRun S p q z [] b = paidPart S p q (localGroup z b (vacant z)) := rfl

theorem paid_split (hs : Monotone S) (a : Edge) (t : List Edge) (b : Side)
    (hp : a.p ≤ a.q) (hq : a.q ≤ r) :
    paidRun S a.p r a.z (a::t) b =
      paidPart S a.p a.q (localGroup a.z b (forward a)) +
      paidRun S a.q r a.w t (backward a) := by
  unfold paidRun paidPart
  rw [← join (f:=fun x => (scan x (a::t) a.z b).paid x (S x)) hp hq (fun p q => scan_int hs (a::t) b a.z p q id measurable_id id)]
  apply congrArg₂ (· + ·)
  · exact same fun x hx => by rw [scan,ite_eq_left hx.2.le]
  exact same fun x hx => by rw [scan,ite_eq_right hx.1.not_ge]

theorem reaches (hr : Recorded S g m p q z l) :
    p < q ∧ q ≤ endpoint l q := by
  have ha := hr.row.seg.left.trans hr.row.seg.right
  induction hr with
  | stop _ _ => exact ⟨ha,le_rfl⟩
  | step _ _ t ih =>
    obtain ⟨hl,hu⟩ := ih (t.row.seg.left.trans t.row.seg.right)
    exact ⟨ha,hl.le.trans hu⟩

#print axioms paid_split
end AppendixE.Fold
