import MStrictResult

/-! The reassignment uses the open interval between each pair of ranks.
Endpoint values have zero probability under the uniform rank law. -/
noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology
set_option maxHeartbeats 1800000

def window (u z ε : ℝ) := Ioo (min u (u+ε*z)) (max u (u+ε*z))
def side (T : ℝ → ℝ) (u z ε : ℝ) := if 0 < ε*z then leftLim T u else T u

theorem window_mass (u z ε : ℝ) :
    volume.real (window u z ε) = |ε| * |z| := by
  rw [window, Real.volume_real_Ioo, ← abs_mul]
  rcases le_total 0 (ε*z) with h|h
  · rw [max_eq_right (le_add_of_nonneg_right h), min_eq_left (le_add_of_nonneg_right h),
      add_sub_cancel_left,max_eq_left h,abs_of_nonneg h]
  rw [max_eq_left (add_le_of_nonpos_right h), min_eq_right (add_le_of_nonpos_right h),
    abs_of_nonpos h, max_eq_left (sub_nonneg.mpr (add_le_of_nonpos_right h))]
  ring

variable {ι : Type} [Fintype ι]

def moved (T : ℝ → ℝ) (u z : ι → ℝ) (ε t : ℝ) :=
  T t + ∑ i, (window (u i) (z i) ε).indicator
    (fun x => side T (u i) (z i) ε - T x) t

def law (T : ℝ → ℝ) (u z : ι → ℝ) (ε : ℝ) := R.map (moved T u z ε)

variable {T : ℝ → ℝ} {u z : ι → ℝ} {ε α β : ℝ}

theorem moved_meas (hm : Measurable T) (u z : ι → ℝ) (ε : ℝ) :
    Measurable (moved T u z ε) := by
  unfold moved
  exact hm.add (Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_const.sub hm).indicator measurableSet_Ioo)

instance law_prob (T : ℝ → ℝ) (u z : ι → ℝ) (ε : ℝ)
    [Fact (Measurable T)] : IsProbabilityMeasure (law T u z ε) :=
  Measure.isProbabilityMeasure_map (moved_meas Fact.out u z ε).aemeasurable

theorem law_base (T : ℝ → ℝ) (u z : ι → ℝ) : law T u z 0 = R.map T := by
  have he : moved T u z 0 = T := by
    funext t
    simp [moved,window]
  rw [law,he]

def Apart (u z : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, u i < u j → max (u i) (u i+ε*z i) < min (u j) (u j+ε*z j)

theorem apart_small (u z : ι → ℝ) : ∀ᶠ ε in 𝓝 0, Apart u z ε := by
  unfold Apart
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : u i < u j
  · have hc : Continuous (fun ε => max (u i) (u i+ε*z i)) := by fun_prop
    have hd : Continuous (fun ε => min (u j) (u j+ε*z j)) := by fun_prop
    have hd' := isOpen_lt hc hd |>.mem_nhds (x := (0:ℝ)) (by simpa using h)
    filter_upwards [hd'] with ε he _
    exact he
  exact Eventually.of_forall (fun _ h' => (h h').elim)

theorem local_small (z : ι → ℝ) (hu : ∀ i, u i ∈ Ioo α β) :
    ∀ᶠ ε in 𝓝 0, ∀ i, window (u i) (z i) ε ⊆ Ioo α β := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun ε : ℝ => u i+ε*z i) := by fun_prop
  have h : ∀ᶠ ε in 𝓝 0, u i+ε*z i ∈ Ioo α β :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using hu i))
  filter_upwards [h] with ε he
  exact Ioo_subset_Ioo (le_min (hu i).1.le he.1.le) (max_le (hu i).2.le he.2.le)

omit [Fintype ι] in
theorem Apart.single (h : Apart u z ε) (hi : Injective u) {i j : ι}
    {t : ℝ} (ht : t ∈ window (u i) (z i) ε) (hj : j ≠ i) :
    t ∉ window (u j) (z j) ε := by
  intro ht'
  rcases lt_or_gt_of_ne (hi.ne hj) with hji|hij
  · exact (ht'.2.trans (h j i hji)).not_ge ht.1.le
  exact (ht.2.trans (h i j hij)).not_ge ht'.1.le

theorem moved_inside (T : ℝ → ℝ) (hi : Injective u) (h : Apart u z ε) {i : ι}
    {t : ℝ} (ht : t ∈ window (u i) (z i) ε) :
    moved T u z ε t = side T (u i) (z i) ε := by
  rw [moved,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem ht]
  · ring
  intro j _ hj
  exact indicator_of_notMem (h.single hi ht hj) _

theorem moved_off (T : ℝ → ℝ) {t : ℝ} (ht : ∀ i, t ∉ window (u i) (z i) ε) :
    moved T u z ε t = T t := by
  rw [moved,Finset.sum_eq_zero (fun i _ => indicator_of_notMem (ht i) _),add_zero]

def delta (T F : ℝ → ℝ) (u z ε t : ℝ) :=
  (window u z ε).indicator (fun x => F (side T u z ε) - F (T x)) t

theorem difference (T F : ℝ → ℝ) (hi : Injective u) (h : Apart u z ε) (t : ℝ) :
    F (moved T u z ε t) - F (T t) = ∑ i, delta T F (u i) (z i) ε t := by
  by_cases ht : ∃ i, t ∈ window (u i) (z i) ε
  · obtain ⟨i,ht⟩ := ht
    rw [moved_inside T hi h ht, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      delta,indicator_of_mem ht]
    intro j _ hj
    exact indicator_of_notMem (h.single hi ht hj) _
  push Not at ht
  rw [moved_off T ht,sub_self]
  exact (Finset.sum_eq_zero (fun i _ => indicator_of_notMem (ht i) _)).symm

#print axioms difference
#print axioms apart_small
#print axioms local_small
end MainPaper.Response
