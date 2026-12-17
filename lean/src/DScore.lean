import Mills
import Score
import AAction

/-! Exact Gaussian score bound in D.5. Work with Lebesgue measure and
move the Gaussian factors into the testing function and its dual norm. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory NormalTail
set_option maxHeartbeats 1600000

def ratio (v : ℝ) := Q v / φ v
def cutoff (v : ℝ) := v + ratio v
def normSq (u v : ℝ) := (∫ x in Ioc u v, 1 / φ x) + ratio v / φ v
def band (u v : ℝ) := (Ioc u v).indicator (fun _ : ℝ => (1:ℝ))
def weight (u v x : ℝ) := band u v x + (Ioi v).indicator (fun t => φ t / φ v) x

theorem ratio_nonneg (v : ℝ) : 0 ≤ ratio v :=
  div_nonneg (integral_nonneg fun t => (phi_pos t).le) (phi_pos _).le
theorem le_cutoff (v : ℝ) : v ≤ cutoff v := le_add_of_nonneg_right (ratio_nonneg _)

theorem band_eval {u v : ℝ} (h : u ≤ v) :
    Integrable (band u v) volume ∧ (∫ x, band u v x) = v-u := by
  unfold band
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,volume_real_Ioc_of_le h,
    smul_eq_mul,mul_one]

theorem weight_eval {u v : ℝ} (h : u ≤ v) :
    Integrable (weight u v) volume ∧ (∫ x, weight u v x) = cutoff v - u := by
  have hi := (int_phi.div_const (φ v)).indicator (measurableSet_Ioi (a:=v))
  refine ⟨(band_eval h).1.add hi,?_⟩
  unfold weight
  rw [integral_add (band_eval h).1 hi,(band_eval h).2,integral_indicator measurableSet_Ioi,
    integral_div,← integral_Ici_eq_integral_Ioi]
  unfold cutoff ratio Q
  ring

theorem phi_cont : Continuous φ := continuous_iff_continuousAt.mpr
  fun x => (phi_deriv x).continuousAt

theorem reciprocal_int (u v : ℝ) : IntegrableOn (fun x => 1 / φ x) (Ioc u v) :=
  ((continuous_const.div phi_cont (fun x => (phi_pos x).ne')).continuousOn.integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

theorem norm_pos {u v : ℝ} (h : u < v) : 0 < normSq u v := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioc u v) := integrableOn_const (by simp)
  have hh : (∫ _ in Ioc u v, (1:ℝ)) ≤ ∫ x in Ioc u v, 1 / φ x :=
    integral_mono hi (reciprocal_int _ _) fun x =>
      (le_div_iff₀ (phi_pos x)).mpr (by linarith [phi_bound x])
  rw [setIntegral_const,volume_real_Ioc_of_le h.le,smul_eq_mul,mul_one] at hh
  exact add_pos_of_pos_of_nonneg ((sub_pos.mpr h).trans_le hh)
    (div_nonneg (ratio_nonneg _) (phi_pos _).le)

theorem weight_sq (u v : ℝ) :
    Integrable (fun x => (weight u v x / √(φ x))^2) volume ∧
    (∫ x, (weight u v x / √(φ x))^2) = normSq u v := by
  have h1 := (integrable_indicator_iff measurableSet_Ioc).mpr (reciprocal_int u v)
  have h2 := (int_phi.div_const ((φ v)^2)).indicator (measurableSet_Ioi (a:=v))
  have he : (fun x => (weight u v x / √(φ x))^2) =
      fun x => (Ioc u v).indicator (fun t => 1/φ t) x +
        (Ioi v).indicator (fun t => φ t/(φ v)^2) x := by
    funext x
    rw [div_pow,sq_sqrt (phi_pos x).le]
    unfold weight band
    rcases le_or_gt x v with hx|hx
    · have hn : x ∉ Ioi v := not_lt_of_ge hx
      rw [indicator_of_notMem hn,indicator_of_notMem hn]
      by_cases hu : x ∈ Ioc u v <;> simp [hu]
    have hh : x ∈ Ioi v := hx
    have hn : x ∉ Ioc u v := fun hz => hx.not_ge hz.2
    rw [indicator_of_notMem hn,indicator_of_notMem hn,indicator_of_mem hh,indicator_of_mem hh]
    have hp := phi_pos x
    have hq := phi_pos v
    field_simp
    ring
  rw [he]
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    integral_div,← integral_Ici_eq_integral_Ioi]
  unfold normSq ratio Q
  rw [div_div, sq]

theorem weight_left {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) (x : ℝ) (hx : x ≤ cutoff v) :
    weight u v x ≤ band u (cutoff v) x := by
  unfold weight band
  rcases le_or_gt x v with h|h
  · have hn : x ∉ Ioi v := not_lt_of_ge h
    rw [indicator_of_notMem hn,add_zero]
    by_cases he : u < x
    · simp [mem_Ioc,he,h,hx]
    · simp [mem_Ioc,he]
  have hw : x ∈ Ioc u (cutoff v) := ⟨hv.trans h,hx⟩
  have hn : x ∉ Ioc u v := fun hz => h.not_ge hz.2
  rw [indicator_of_mem hw,indicator_of_notMem hn,zero_add,indicator_of_mem (show x ∈ Ioi v from h)]
  apply (div_le_one (phi_pos _)).mpr
  unfold φ
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) c_bounds.1.le

theorem weight_right {u v : ℝ} (x : ℝ) (hx : cutoff v < x) :
    band u (cutoff v) x ≤ weight u v x := by
  have hn : x ∉ Ioc u (cutoff v) := fun hz => hx.not_ge hz.2
  unfold weight band
  rw [indicator_of_notMem hn]
  exact add_nonneg (indicator_nonneg (fun _ _ => by norm_num) _)
    (indicator_nonneg (fun t _ => div_nonneg (phi_pos t).le (phi_pos _).le) _)

theorem product {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (h1 : Integrable (fun x => (a x)^2) volume) (h2 : Integrable (fun x => (b x)^2) volume) :
    Integrable (fun x => a x*b x) volume := by
  apply (h1.add h2).mono' (ha.mul hb).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  change |a x*b x| ≤ a x^2+b x^2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a x+b x)],by nlinarith [sq_nonneg (a x-b x)]⟩

theorem score_interval {f : ℝ → ℝ} {u v K : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (hf : Monotone f) (hi : Integrable (fun x => f x^2*φ x) volume)
    (hk : 0 ≤ K) (hn : normSq u v ≤ K^2) :
    (∫ x in u..cutoff v, f x) ≤ K*√(∫ x, f x^2*φ x) := by
  have hw := weight_eval hv.le
  have hcut := hv.le.trans (le_cutoff v)
  have ha := band_eval hcut
  have hw2 := weight_sq u v
  have hφ : Measurable φ := phi_cont.measurable
  have hf1 : Measurable f := hf.measurable
  have hf2 : (fun x => (f x * √(φ x))^2) = (fun x => f x^2*φ x) := by
    funext x
    rw [mul_pow,sq_sqrt (phi_pos x).le]
  have hcross : (fun x => weight u v x / √(φ x) * (f x * √(φ x))) =
      (fun x => weight u v x*f x) := by
    funext x
    have h : 0 < √(φ x) := sqrt_pos.mpr (phi_pos x)
    field_simp
  have hm : Measurable (weight u v) := by
    unfold weight band
    exact (measurable_const.indicator measurableSet_Ioc).add
      ((hφ.div_const _).indicator measurableSet_Ioi)
  have hif : Integrable (fun x => (f x*√(φ x))^2) volume := hf2.symm ▸ hi
  have hiw := product (a:=fun x => weight u v x / √(φ x)) (b:=fun x => f x * √(φ x)) (hm.div hφ.sqrt) (hf1.mul hφ.sqrt) hw2.1 hif
  have hpos : 0 < ∫ x, (weight u v x / √(φ x))^2 := by rw [hw2.2]; exact norm_pos hv
  have hh := Score.projection hif hw2.1 hiw hpos
  rw [hcross,hf2,hw2.2] at hh
  rw [hcross] at hiw
  have haf : (fun x => band u (cutoff v) x * f x) = (Ioc u (cutoff v)).indicator f := by
    funext x
    by_cases he : x ∈ Ioc u (cutoff v) <;> simp [band,he]
  have hia : Integrable (fun x => band u (cutoff v) x * f x) volume := by
    rw [haf,integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcut).mp hf.intervalIntegrable
  have he := Score.push hf ha.1 hw.1 hia hiw (ha.2.trans hw.2.symm)
    (weight_left hu hv) weight_right
  rw [haf,integral_indicator measurableSet_Ioc] at he
  rw [intervalIntegral.integral_of_le hcut]
  apply he.trans
  have hp : 0 ≤ ∫ x, f x^2*φ x := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (phi_pos _).le
  have h := hh.trans (mul_le_mul_of_nonneg_right hn hp)
  rw [← sq_sqrt hp,← mul_pow] at h
  nlinarith only [h,mul_nonneg hk (sqrt_nonneg (∫ x, f x^2*φ x))]

#print axioms score_interval
end AppendixD.Switch
