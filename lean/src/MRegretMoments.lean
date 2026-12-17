import MRegretTent
import MRegretPointData

/-! Expected fraction and first distance moment of a crossing. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Real Set
set_option maxHeartbeats 1800000

theorem frac_range (j : Jump) (x v : ℝ) : j.frac x v ∈ Icc (0:ℝ) 1 := by
  unfold Jump.frac
  split <;> exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X V : Ω → ℝ} {γ : ℝ → ℝ} {ι : Type*} [Fintype ι]

def share (P : Measure Ω) (X V : Ω → ℝ) (j : Jump) :=
  ∫ ω, j.frac (X ω) (V ω) ∂P

def distance (P : Measure Ω) (X V : Ω → ℝ) (j : Jump) :=
  ∫ ω, |X ω-j.x| * j.frac (X ω) (V ω) ∂P

omit [IsProbabilityMeasure P] in
theorem share_nonneg (P : Measure Ω) (X V : Ω → ℝ) (j : Jump) :
    0 ≤ share P X V j := integral_nonneg fun _ => (frac_range _ _ _).1

omit [IsProbabilityMeasure P] in
theorem distance_nonneg (P : Measure Ω) (X V : Ω → ℝ) (j : Jump) :
    0 ≤ distance P X V j :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (frac_range _ _ _).1

theorem frac_meas (hx : Measurable X) (hv : Measurable V) (j : Jump) :
    Measurable (fun ω => j.frac (X ω) (V ω)) := by
  unfold Jump.frac
  apply Measurable.ite (measurableSet_le hx measurable_const) <;> fun_prop

theorem frac_int (P : Measure Ω) [IsProbabilityMeasure P] (hx : Measurable X)
    (hv : Measurable V) (j : Jump) : Integrable (fun ω => j.frac (X ω) (V ω)) P := by
  apply Integrable.of_bound (frac_meas hx hv j).aestronglyMeasurable 1
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (frac_range _ _ _).1]
  exact (frac_range _ _ _).2

theorem distance_int (hx : Measurable X) (hv : Measurable V) (hi : Integrable X P)
    (j : Jump) : Integrable (fun ω => |X ω-j.x| * j.frac (X ω) (V ω)) P := by
  apply (hi.sub (integrable_const j.x)).abs.mul_bdd
    (frac_meas hx hv j).aestronglyMeasurable (c:=1)
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (frac_range _ _ _).1]
  exact (frac_range _ _ _).2

theorem full_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hx : Measurable X) (hv : Measurable V) {j : Jump} (hj : j.l < j.r) :
    P.real {ω | j.full (X ω) (V ω)} ≤ share P X V j := by
  classical
  have hm : MeasurableSet {ω | j.full (X ω) (V ω)} :=
    ((measurableSet_lt hx measurable_const).inter (measurableSet_le measurable_const hv)).union
      ((measurableSet_lt measurable_const hx).inter (measurableSet_le hv measurable_const))
  rw [← integral_indicator_one hm]
  apply integral_mono ((integrable_const (1:ℝ)).indicator hm) (frac_int P hx hv j)
  intro ω
  rw [Set.indicator_apply]
  split
  · rename_i h
    change 1 ≤ j.frac (X ω) (V ω)
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [fraction_high hj h₂,ite_eq_left h₁.le]
    rw [fraction_low hj h₂,ite_eq_right (not_le.mpr h₁)]
  exact (frac_range _ _ _).1

theorem full_union_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hx : Measurable X) (hv : Measurable V) (J : ι → Jump) (hj : ∀ i, (J i).l < (J i).r) :
    P.real (⋃ i, {ω | (J i).full (X ω) (V ω)}) ≤ ∑ i, share P X V (J i) :=
  (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun i _ => full_le P hx hv (hj i)))

theorem summed_distance (h : Density P X γ) (hv : Measurable V) (hi : Integrable X P)
    (J : ι → Jump) {D : ℝ} (hd : 0 < D)
    (hD : ∀ᵐ t ∂volume, ∑ i, γ ((J i).x+t) ≤ D) :
    (∑ i, share P X V (J i))^2 / (4*D) ≤ ∑ i, distance P X V (J i) := by
  let m := ∑ i, share P X V (J i)
  let b := m/(2*D)
  have hb : 0 ≤ b := div_nonneg (Finset.sum_nonneg fun _ _ => share_nonneg _ _ _ _) (by positivity)
  have step (j : Jump) :
      b*share P X V j ≤ distance P X V j + ∫ ω, tent b (X ω-j.x) ∂P := by
    unfold share distance
    have h₁ := distance_int h.meas hv hi j
    have h₂ := (h.translate hb j.x).1
    rw [← integral_const_mul,← integral_add h₁ h₂]
    apply integral_mono ((frac_int P h.meas hv j).const_mul b) (h₁.add h₂)
    intro ω
    simp only [Pi.add_apply]
    have hr := frac_range j (X ω) (V ω)
    have h' : (b-|X ω-j.x|) * j.frac (X ω) (V ω) ≤ tent b (X ω-j.x) :=
      (mul_le_mul_of_nonneg_right (le_max_right 0 _) hr.1).trans
        (mul_le_of_le_one_right (le_max_left _ _) hr.2)
    linarith only [h']
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step (J i))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  have he : m^2/(4*D) = b*m - D*b^2 := by unfold b; field_simp; ring
  rw [he]
  exact sub_le_iff_le_add.mpr (hs.trans (add_le_add_right
    (h.tents hb (fun i => (J i).x) hD) _))

theorem single_distance (h : Density P X γ) (hv : Measurable V) (hi : Integrable X P)
    (j : Jump) {D : ℝ} (hd : 0 < D) (hD : ∀ᵐ t ∂volume, γ t ≤ D) :
    share P X V j ^ 2 / (4*D) ≤ distance P X V j := by
  have ht : ∀ᵐ t ∂volume, γ (j.x+t) ≤ D :=
    (measurePreserving_add_left volume j.x).quasiMeasurePreserving.ae hD
  simpa using summed_distance h hv hi (fun _ : Unit => j) hd (by simpa using ht)

#print axioms full_union_le
#print axioms summed_distance
#print axioms single_distance
end MainPaper.Cross
