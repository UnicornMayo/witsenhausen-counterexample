import ESpaceSlice
import ESpaceMass

/-! Build the two half-law comparison problems from the actual
successive retained groups of the sender. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory ProbabilityTheory AppendixA AppendixD Bayes Force AppendixE.End
set_option maxHeartbeats 1800000

variable {S g : ℝ → ℝ} {m b p q r z w : ℝ}

private theorem supported (h : Retained S g m p q z) :
    ∀ᵐ x ∂slab p q, |S x-z| ≤ 0.375 := by
  have ha : slab p q ≪ group p q := by
    rw [slab_law (h.seg.left.trans h.seg.right)]
    exact Measure.smul_absolutelyContinuous
  exact ha.ae_le h.ae

theorem centered (hs : Response S g) (h : Retained S g m p q z) :
    Centered (slab p q) (fun x => S x-z) 0.375 0.011 := by
  have hp := h.seg.left.trans h.seg.right
  have hm := M_pos hp
  have hn : 0 < slab p q univ := by
    rw [←slab_mass hp.le,measureReal_def] at hm
    exact (ENNReal.toReal_pos_iff.mp hm).1
  refine ⟨hn,hs.fit.measurable.sub_const _,by norm_num,by norm_num,supported h,?_,?_⟩
  · rw [integral_sub (action_int hs).restrict (integrable_const _),slab_mean h,
      integral_const,smul_eq_mul,slab_mass hp.le,sub_self]
  rw [slab_integral hp,slab_mass hp.le]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [h.mean,groupMean]
  exact h.variance.le.trans (by norm_num)

theorem centered_reverse (hs : Response S g) (h : Retained S g m p q z) :
    Centered (slab p q) (fun x => z-S x) 0.375 0.011 := by
  have hc := centered hs h
  refine ⟨hc.mass,measurable_const.sub hs.fit.measurable,hc.radius,hc.nonneg,
    hc.bound.mono (fun _ hx => by rwa [abs_sub_comm]),?_,?_⟩
  · rw [show (fun x => z-S x) = fun x => -(S x-z) by ext; ring,integral_neg,hc.zero,neg_zero]
  rw [show (fun x => (z-S x)^2) = fun x => (S x-z)^2 by ext; ring]
  exact hc.var

theorem response_mono (hs : Response S g) : Monotone S := by
  intro x y h
  rcases h.eq_or_lt with he|he
  · rw [he]
  have ht := hs.best x (S y)
  have hu := hs.best y (S x)
  unfold cost at ht hu
  by_contra! hf
  linarith only [ht,hu,mul_pos (sub_pos.mpr he) (sub_pos.mpr hf)]

private theorem earlier (hs : Response S g) (h : Retained S g m p q z) :
    ∀ᵐ x ∂left p, S x-z ≤ -4.375 := by
  have hpq := (h.seg.left.trans h.seg.right).le
  have hl := abs_le.mp (h.spread p (left_mem_Icc.mpr hpq))
  have hu := abs_le.mp (h.spread q (right_mem_Icc.mpr hpq))
  have hc : S m = m := (h.seg.agrees (show m ∈ Ioo p q from
    ⟨h.seg.left,h.seg.right⟩)).trans h.seg.fixed
  have hm := abs_le.mp (h.spread m ⟨h.seg.left.le,h.seg.right.le⟩)
  rw [h.seg.fixed] at hm
  apply (ae_restrict_iff' measurableSet_Iio).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Icc.compl).mp h.isolated.2] with x hx
  intro hx'
  have he : x < p := hx'
  have hh := response_mono hs (he.trans h.seg.left).le
  rcases hx (fun hh' => he.not_ge hh'.1) with hn|hn <;> linarith

private theorem later (hs : Response S g) (h : Retained S g m p q z) :
    ∀ᵐ x ∂right q, z-S x ≤ -3.225 := by
  have hpq := (h.seg.left.trans h.seg.right).le
  have hl := abs_le.mp (h.spread p (left_mem_Icc.mpr hpq))
  have hu := abs_le.mp (h.spread q (right_mem_Icc.mpr hpq))
  have hc : S m = m := (h.seg.agrees (show m ∈ Ioo p q from
    ⟨h.seg.left,h.seg.right⟩)).trans h.seg.fixed
  have hm := abs_le.mp (h.spread m ⟨h.seg.left.le,h.seg.right.le⟩)
  rw [h.seg.fixed] at hm
  have hga : source ≪ volume := gaussianReal_absolutelyContinuous _ (by norm_num)
  rw [right,←Measure.restrict_congr_set (hga.ae_le Ioi_ae_eq_Ici)]
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Icc.compl).mp h.isolated.2] with x hx
  intro hx'
  have he : q < x := hx'
  have hh := response_mono hs (h.seg.right.trans he).le
  rcases hx (fun hh' => he.not_ge hh'.2) with hn|hn <;> linarith

theorem slice_left (hs : Response S g) (c : Violation S g m b p q r z w) :
    Slice (slab p q) (left p) (fun x => S x-z) 4.375 1000 := by
  have hr := c.left.toRetained
  refine ⟨centered hs hr,by norm_num,earlier hs hr,?_⟩
  rw [slab_mass (hr.seg.left.trans hr.seg.right).le,left,measureReal_restrict_apply_univ]
  apply (measureReal_mono (Set.subset_univ _)).trans
  rw [probReal_univ]
  linarith only [c.heavy]

theorem slice_right (hs : Response S g) (c : Violation S g m b p q r z w) :
    Slice (slab q r) (right r) (fun x => w-S x) 3.225 1 := by
  have hr := c.right.toRetained
  refine ⟨centered_reverse hs hr,by norm_num,later hs hr,?_⟩
  rw [slab_mass (hr.seg.left.trans hr.seg.right).le,G_mass,one_mul]
  exact c.light

#print axioms slice_left
#print axioms slice_right
end AppendixE.Space
