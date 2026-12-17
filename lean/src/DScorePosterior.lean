import DScore

/-! The score of a shifted Gaussian mixture under an arbitrary finite
population. The tilted likelihood and its derivative are bounded by
constants on compact observation intervals, even for unbounded actions. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory NormalTail
set_option maxHeartbeats 1350000

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {b : Ω → ℝ}

def tiltAt (b : Ω → ℝ) (x : ℝ) (i : Ω) := exp (x*b i-(b i)^2/2)
def Z (μ : Measure Ω) (b : Ω → ℝ) (x : ℝ) := ∫ i, tiltAt b x i ∂μ
def Z' (μ : Measure Ω) (b : Ω → ℝ) (x : ℝ) := ∫ i, b i * tiltAt b x i ∂μ
def Φ (μ : Measure Ω) (b : Ω → ℝ) (x : ℝ) := Z' μ b x / Z μ b x

theorem tilt_int (hb : Measurable b) (x : ℝ) : Integrable (tiltAt b x) μ := by
  refine (integrable_const (exp (x^2/2))).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (show Measurable (tiltAt b x) by unfold tiltAt; fun_prop).aestronglyMeasurable
  intro i
  rw [Real.norm_eq_abs,tiltAt,abs_of_pos (exp_pos _),exp_le_exp]
  linarith only [sq_nonneg (x-b i)]

omit [MeasurableSpace Ω] in
theorem deriv_bound (b : Ω → ℝ) (x : ℝ) {s : ℝ} (hs : s ∈ Metric.ball x 1) (i : Ω) :
    ‖b i * tiltAt b s i‖ ≤ exp ((|x|+2)^2/2) := by
  rw [Metric.mem_ball,Real.dist_eq] at hs
  have hw : |s| ≤ |x|+1 := by linarith only [abs_sub_abs_le_abs_sub s x,hs]
  rw [Real.norm_eq_abs,abs_mul,tiltAt,abs_of_pos (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_right (show |b i| ≤ exp |b i| by
    linarith only [Real.add_one_le_exp |b i|]) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  have he : s*b i ≤ (|x|+1)*|b i| :=
    (le_abs_self (s*b i)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  linarith only [sq_nonneg (|x|+2-|b i|),he,sq_abs (b i)]

theorem deriv_int (hb : Measurable b) (x : ℝ) :
    Integrable (fun i => b i * tiltAt b x i) μ := by
  refine (integrable_const (exp ((|x|+2)^2/2))).mono' ?_
    (Filter.Eventually.of_forall (deriv_bound b x (Metric.mem_ball_self zero_lt_one)))
  exact (show Measurable (fun i => b i * tiltAt b x i) by unfold tiltAt; fun_prop).aestronglyMeasurable

theorem tilt_deriv (hb : Measurable b) (x : ℝ) : HasDerivAt (Z μ b) (Z' μ b x) x := by
  have he (i : Ω) (s : ℝ) (_ : s ∈ Metric.ball x 1) :
      HasDerivAt (fun y => tiltAt b y i) (b i * tiltAt b s i) s := by
    refine ((((hasDerivAt_id' s).mul_const (b i)).sub_const ((b i)^2/2)).exp).congr_deriv ?_
    unfold tiltAt
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=tiltAt b)
    (F':=fun s i => b i * tiltAt b s i) (Metric.ball_mem_nhds x zero_lt_one)
    (.of_forall fun y => (tilt_int (μ:=μ) hb y).aestronglyMeasurable)
    (tilt_int hb x) (deriv_int hb x).aestronglyMeasurable
    (.of_forall fun i s hs => deriv_bound b x hs i)
    (integrable_const _) (.of_forall he)).2

theorem Z_pos (hμ : μ ≠ 0) (hb : Measurable b) (x : ℝ) : 0 < Z μ b x := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (tilt_int hb x)).mpr
  have he : Function.support (tiltAt b x) = univ := by
    ext i
    simp [Function.mem_support,tiltAt,exp_ne_zero]
  change 0 < μ (Function.support (tiltAt b x))
  rw [he]
  exact Measure.measure_univ_pos.mpr hμ

theorem logZ_deriv (hμ : μ ≠ 0) (hb : Measurable b) (x : ℝ) :
    HasDerivAt (fun z => log (Z μ b z)) (Φ μ b x) x :=
  (tilt_deriv hb x).log (Z_pos hμ hb x).ne'

theorem score_support (hμ : μ ≠ 0) (hb : Measurable b) (x y : ℝ) :
    (y-x) * Φ μ b x + log (Z μ b x) ≤ log (Z μ b y) := by
  let a := (y-x)*Φ μ b x
  have hx := Z_pos hμ hb x
  have h1 := (tilt_int (μ:=μ) hb x).const_mul (1-a)
  have h2 := (deriv_int (μ:=μ) hb x).const_mul (y-x)
  have ht : (∫ i, exp a*((1-a)*tiltAt b x i+(y-x)*(b i*tiltAt b x i)) ∂μ) ≤ Z μ b y := by
    apply integral_mono ((h1.add h2).const_mul _) (tilt_int hb y)
    intro i
    change exp a*((1-a)*tiltAt b x i+(y-x)*(b i*tiltAt b x i)) ≤ tiltAt b y i
    have he : tiltAt b y i = exp a*tiltAt b x i*exp ((y-x)*b i-a) := by
      unfold tiltAt
      rw [← exp_add,← exp_add]
      congr 1
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((y-x)*b i-a))
      (mul_pos (exp_pos a) (show 0 < tiltAt b x i from exp_pos _)).le]
  rw [integral_const_mul,integral_add h1 h2,integral_const_mul,integral_const_mul] at ht
  change exp a*((1-a)*Z μ b x+(y-x)*Z' μ b x) ≤ Z μ b y at ht
  have he : (1-a)*Z μ b x+(y-x)*Z' μ b x = Z μ b x := by
    unfold a Φ
    field_simp
    ring
  rw [he] at ht
  rw [← exp_le_exp,exp_log (Z_pos hμ hb y),exp_add,exp_log hx]
  exact ht

theorem score_monotone (hμ : μ ≠ 0) (hb : Measurable b) : Monotone (Φ μ b) := by
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [score_support hμ hb x y,score_support hμ hb y x]

/-- The fitted estimator identity at actions s−b, written without division. -/
def FittedAt (μ : Measure Ω) (b : Ω → ℝ) (s : ℝ) (g : ℝ → ℝ) := ∀ y : ℝ,
  g y * (∫ i, AppendixA.phi (y-(s-b i)) ∂μ) =
    ∫ i, (s-b i)*AppendixA.phi (y-(s-b i)) ∂μ

theorem phi_eq (x : ℝ) : AppendixA.phi x = φ x := by
  unfold AppendixA.phi φ c
  rw [show π/(1/2) = 2*π by ring,show -x^2/2 = -(1/2:ℝ)*x^2 by ring]
  ring

theorem fitted_score {s : ℝ} {g : ℝ → ℝ} (hμ : μ ≠ 0) (hb : Measurable b)
    (hfit : FittedAt μ b s g) (x : ℝ) : Φ μ b x = s-g (s-x) := by
  have h := hfit (s-x)
  have he (i : Ω) : AppendixA.phi (s-x-(s-b i)) = φ x*tiltAt b x i := by
    rw [phi_eq,φ,φ,tiltAt,mul_assoc,← exp_add]
    congr 2
    ring
  have hx : (fun i => (s-b i)*(φ x*tiltAt b x i)) =
      (fun i => φ x*(s*tiltAt b x i-b i*tiltAt b x i)) := by
    funext i
    ring
  simp only [he] at h
  rw [hx,integral_const_mul,integral_const_mul,integral_sub
    ((tilt_int hb x).const_mul s) (deriv_int hb x),integral_const_mul] at h
  unfold Φ
  rw [div_eq_iff (Z_pos hμ hb x).ne']
  apply mul_left_cancel₀ (phi_pos x).ne'
  unfold Z' Z
  linarith only [h]

theorem score_bound {s u v K : ℝ} {g : ℝ → ℝ} (hμ : μ ≠ 0) (hb : Measurable b)
    (hg : AppendixA.Estimator g) (hfit : FittedAt μ b s g)
    (hu : 0 ≤ u) (hv : u < v) (hk : 0 ≤ K) (hn : normSq u v ≤ K^2) :
    Z μ b (cutoff v) ≤ exp (K*√(AppendixA.risk g s))*Z μ b u := by
  have he : (fun x => (Φ μ b x)^2*φ x) = fun x => AppendixA.riskAt g s (-x) := by
    funext x
    rw [fitted_score hμ hb hfit,AppendixA.riskAt,AppendixA.err,phi_eq]
    simp only [φ,neg_sq]
    ring
  have hi : Integrable (fun x => (Φ μ b x)^2*φ x) volume := by
    rw [he]; exact (hg.int_risk s).comp_neg
  have hm := score_monotone hμ hb
  have h := score_interval hu hv hm hi hk hn
  rw [he,integral_neg_eq_self,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => logZ_deriv hμ hb x) hm.intervalIntegrable] at h
  rw [← log_le_log_iff (Z_pos hμ hb _) (mul_pos (exp_pos _) (Z_pos hμ hb _)),
    log_mul (exp_pos _).ne' (Z_pos hμ hb u).ne',log_exp]
  exact sub_le_iff_le_add.mp h

#print axioms score_bound
end AppendixD.Switch
