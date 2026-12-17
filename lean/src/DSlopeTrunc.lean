import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Variance under a Gaussian tilt of a symmetric interval.
Use the third central moment instead of conditioning two independent draws
on their sum. The parameter p is the precision (the reciprocal variance). -/
noncomputable section
namespace AppendixD.Trunc
open Real Set MeasureTheory Filter Topology
open scoped Interval
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def w (p t x : ℝ) := exp (t*x-p*x^2/2)
def raw (p t : ℝ) (j : ℕ) (x : ℝ) := x^j*w p t x
def M (p b t : ℝ) (j : ℕ) := ∫ x in Icc (-b) b, raw p t j x
def mean (p b t : ℝ) := M p b t 1 / M p b t 0
def V (p b t : ℝ) := M p b t 2 / M p b t 0 - mean p b t^2

variable {p b t : ℝ}

theorem pos (p t x : ℝ) : 0 < w p t x := exp_pos _
theorem raw_cont (p t : ℝ) (j : ℕ) : Continuous (raw p t j) := by unfold raw w; fun_prop
theorem raw_int (p b t : ℝ) (j : ℕ) : IntegrableOn (raw p t j) (Icc (-b) b) :=
  (raw_cont p t j).integrableOn_Icc
theorem M_interval (hb : 0 < b) (p t : ℝ) (j : ℕ) :
    M p b t j = ∫ x in -b..b, raw p t j x := by
  rw [M,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith : -b ≤ b)]

theorem mass (hb : 0 < b) (p t : ℝ) : 0 < M p b t 0 := by
  rw [M_interval hb]
  apply intervalIntegral.integral_pos (by linarith) (raw_cont _ _ _).continuousOn
  · exact fun x _ => by simpa [raw] using (pos p t x).le
  · exact ⟨0,⟨by linarith,by linarith⟩,by simpa [raw] using pos p t 0⟩

theorem M_diff (p b t : ℝ) (j : ℕ) :
    HasDerivAt (fun u => M p b u j) (M p b t (j+1)) t := by
  let A := Icc (t-1) (t+1)
  let B := Icc (-b) b
  have ha : A ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Continuous (fun z : ℝ × ℝ => raw p z.1 (j+1) z.2) := by unfold raw w; fun_prop
  have hk : IsCompact (A ×ˢ B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict B) (F:=fun u => raw p u j) (F':=fun u => raw p u (j+1))
    ha (Filter.Eventually.of_forall fun _ => (raw_cont _ _ _).aestronglyMeasurable)
    (raw_int _ _ _ _) (raw_cont _ _ _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx u hu => hC (u,x) ⟨hu,hx⟩)
    (integrable_const C) ?_).2
  refine Filter.Eventually.of_forall fun x u _ => ?_
  exact (((((hasDerivAt_id' u).mul_const x).sub_const (p*x^2/2)).exp).const_mul (x^j)).congr_deriv
    (by unfold raw w; rw [pow_succ]; ring)

theorem w_diff (p t x : ℝ) : HasDerivAt (w p t) ((t-p*x)*w p t x) x := by
  have d := hasDerivAt_id' x
  exact (((d.const_mul t).sub (((d.pow 2).const_mul p).div_const 2)).exp).congr_deriv
    (by simp [w];ring)

theorem mirror {f : ℝ → ℝ} (h : Continuous f) (m b : ℝ) :
    (∫ x in (2*m-b)..b, f x) = ∫ x in m..b, f x + f (2*m-x) := by
  have hg : Continuous (fun x => f (2*m-x)) := by fun_prop
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,show 2*m-m = m by ring,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

theorem M1_nonneg (hb : 0 < b) (ht : 0 ≤ t) (p : ℝ) : 0 ≤ M p b t 1 := by
  rw [M_interval hb,show -b = 2*0-b by ring,mirror (raw_cont _ _ _)]
  apply intervalIntegral.integral_nonneg hb.le
  intro x hx
  have h : w p t (-x) ≤ w p t x := exp_le_exp.mpr (by nlinarith only [mul_nonneg ht hx.1])
  simp only [raw,pow_one,mul_zero,zero_sub]
  linarith only [mul_le_mul_of_nonneg_left h hx.1]

theorem mean_bounds (hb : 0 < b) (ht : 0 ≤ t) (p : ℝ) :
    0 ≤ mean p b t ∧ mean p b t ≤ b ∧ p*mean p b t ≤ t := by
  have hd := mass hb p t
  have he : M p b t 1 ≤ b * M p b t 0 := by
    rw [M,M,← integral_const_mul]
    apply integral_mono_ae (raw_int _ _ _ _) ((raw_int _ _ _ _).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa [raw] using mul_le_mul_of_nonneg_right hx.2 (pos p t x).le
  have hh : (∫ x in -b..b, t*raw p t 0 x-p*raw p t 1 x) = w p t b-w p t (-b) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      exact (w_diff p t x).congr_deriv (by simp [raw];ring)
    · exact (show Continuous (fun x => t*raw p t 0 x-p*raw p t 1 x) by
        unfold raw w;fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (((raw_cont _ _ _).const_mul _).intervalIntegrable _ _)
    (((raw_cont _ _ _).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ← M_interval hb,← M_interval hb] at hh
  have hl : w p t (-b) ≤ w p t b := exp_le_exp.mpr (by nlinarith only [mul_nonneg ht hb.le])
  unfold mean
  refine ⟨div_nonneg (M1_nonneg hb ht p) hd.le,(div_le_iff₀ hd).mpr he,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [hh,hl]

theorem centered (hb : 0 < b) (p t : ℝ) :
    M p b t 1 = mean p b t * M p b t 0 := by
  rw [mean,div_mul_cancel₀ _ (mass hb p t).ne']

theorem skew_aux (hb : 0 < b) (ht : 0 ≤ t) (p : ℝ) :
    0 ≤ ∫ x in -b..b, ((b-mean p b t)^2-(x-mean p b t)^2)*(x-mean p b t)*w p t x := by
  let m := mean p b t
  let f := fun x => ((b-m)^2-(x-m)^2)*(x-m)*w p t x
  have hc : Continuous f := by unfold f w; fun_prop
  obtain ⟨hm,hu,he⟩ := mean_bounds hb ht p
  change 0 ≤ m at hm
  change m ≤ b at hu
  change p*m ≤ t at he
  change 0 ≤ ∫ x in -b..b, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-b) (2*m-b)) (hc.intervalIntegrable _ b),mirror hc]
  apply add_nonneg
  · apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hl : (b-m)^2 ≤ (x-m)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ m-x-(b-m) by linarith [hx.2])
        (show 0 ≤ m-x+(b-m) by linarith [hx.2])]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
      (by linarith [hx.2])) (pos _ _ _).le
  · apply intervalIntegral.integral_nonneg hu
    intro x hx
    have h1 : w p t (2*m-x) ≤ w p t x :=
      exp_le_exp.mpr (by linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr he)])
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 m) 2
    have h3 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hx.1)
    unfold f
    linarith only [mul_le_mul_of_nonneg_left h1 h3]

theorem skew (hb : 0 < b) (ht : 0 ≤ t) (p : ℝ) :
    M p b t 3-3*mean p b t*M p b t 2+2*mean p b t^3*M p b t 0 ≤ 0 := by
  let m := mean p b t
  let A := (b-m)^2-3*m^2
  let B := m^3-(b-m)^2*m
  have h := skew_aux hb ht p
  have hid : (fun x => ((b-mean p b t)^2-(x-mean p b t)^2)*(x-mean p b t)*w p t x) =
      fun x => (3*m*raw p t 2 x-raw p t 3 x)+(A*raw p t 1 x+B*raw p t 0 x) := by
    ext x; unfold raw A B m; ring
  have h1 : IntegrableOn (fun x => 3*m*raw p t 2 x-raw p t 3 x) (Icc (-b) b) :=
    ((raw_int _ _ _ _).const_mul _).sub (raw_int _ _ _ _)
  have h2 : IntegrableOn (fun x => A*raw p t 1 x+B*raw p t 0 x) (Icc (-b) b) :=
    ((raw_int _ _ _ _).const_mul _).add ((raw_int _ _ _ _).const_mul _)
  rw [hid,intervalIntegral.integral_of_le (by linarith : -b ≤ b),← integral_Icc_eq_integral_Ioc,
    integral_add h1 h2,integral_sub ((raw_int _ _ _ _).const_mul _) (raw_int _ _ _ _),
    integral_add ((raw_int _ _ _ _).const_mul _) ((raw_int _ _ _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  change 0 ≤ 3*m*M p b t 2-M p b t 3+(A*M p b t 1+B*M p b t 0) at h
  rw [centered hb p t] at h
  unfold A B m at h
  linarith only [h]

def skewness (p b t : ℝ) :=
  (M p b t 3-3*mean p b t*M p b t 2+2*mean p b t^3*M p b t 0)/M p b t 0

theorem deriv_V (hb : 0 < b) (p t : ℝ) :
    HasDerivAt (V p b) (skewness p b t) t := by
  have hp := (mass hb p t).ne'
  have h0 := M_diff p b t 0
  have h1 := M_diff p b t 1
  have h2 := M_diff p b t 2
  exact ((h2.div h0 hp).sub ((h1.div h0 hp).pow 2)).congr_deriv (by
    unfold skewness mean
    norm_num
    field_simp
    ring)

theorem decreasing (hb : 0 < b) (p : ℝ) : AntitoneOn (V p b) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x _ => (deriv_V hb p x).continuousAt.continuousWithinAt)
    (fun x _ => (deriv_V hb p x).hasDerivWithinAt)
  exact fun x hx => div_nonpos_of_nonpos_of_nonneg
    (skew hb (show 0 ≤ x from interior_subset hx) p) (mass hb p x).le

theorem reflection (hb : 0 < b) (p t : ℝ) : V p b (-t) = V p b t := by
  have h (j : ℕ) : M p b (-t) j = (-1)^j*M p b t j := by
    rw [M_interval hb,M_interval hb,← intervalIntegral.integral_const_mul]
    have hq := intervalIntegral.integral_comp_neg (raw p (-t) j) (a:=-b) (b:=b)
    rw [neg_neg] at hq
    rw [← hq]
    congr 1
    ext x
    simp only [raw,w,neg_sq,neg_eq_neg_one_mul x,mul_pow]
    ring
  unfold V mean
  rw [h 2,h 0,h 1]
  ring

#print axioms decreasing
#print axioms reflection
end AppendixD.Trunc
