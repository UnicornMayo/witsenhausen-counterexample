import Separation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Gaussian inputs for Appendix D.3. The tail identities use the
ordinary Lebesgue integral, with no tail table. -/

open Real Set Filter Topology MeasureTheory
namespace NormalTail
noncomputable section

def c := 1 / √(π / (1/2))
def φ (x : ℝ) := c * exp (-(1/2) * x^2)
def raw (j : ℕ) (x : ℝ) := x^j*φ x
def Q (b : ℝ) := ∫ x in Ici b, φ x

theorem c_bounds : 0 < c ∧ c ≤ 2/5 := by
  unfold c
  constructor
  · positivity
  apply (div_le_iff₀ (by positivity : 0 < √(π / (1/2)))).mpr
  have h := Real.sq_sqrt (show 0 ≤ π/(1/2) by positivity)
  nlinarith [pi_gt_d2,Real.sqrt_nonneg (π / (1/2))]

theorem phi_pos (x : ℝ) : 0 < φ x := mul_pos c_bounds.1 (exp_pos _)

theorem phi_bound (x : ℝ) : φ x ≤ 2/5 :=
  (mul_le_of_le_one_right c_bounds.1.le
    (exp_le_one_iff.mpr (by nlinarith : -(1/2)*x^2 ≤ 0))).trans c_bounds.2

theorem phi_deriv (x : ℝ) : HasDerivAt φ (-x*φ x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_mul (-(1/2))).exp.const_mul c
  exact h.congr_deriv (by norm_num [φ]; ring)

theorem int_raw (j : ℕ) : Integrable (raw j) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0 : ℝ) < 1/2) (show (-1 : ℝ) < (j : ℝ) by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))).const_mul c
  unfold raw φ
  simpa only [Real.rpow_natCast,mul_left_comm c] using h

theorem int_phi : Integrable φ := by
  have h : raw 0 = φ := by ext x; simp [raw]
  rw [← h]; exact int_raw 0

theorem limit_raw (j : ℕ) : Tendsto (raw j) atTop (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (by norm_num : 0 < (1/2 : ℝ)) (j : ℝ)
  rw [cocompact_eq_atBot_atTop] at h
  have hx := (h.mono_left le_sup_right).const_mul c
  rw [mul_zero] at hx
  apply hx.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [abs_of_nonneg hx,Real.rpow_natCast]
  unfold raw φ
  ring

theorem recur (j : ℕ) (b : ℝ) :
    (∫ x in Ici b, raw (j+1) x) = raw j b + j*(∫ x in Ici b, raw (j-1) x) := by
  have hd (x : ℝ) (_ : x ∈ Ici b) : HasDerivAt (raw j)
      ((j : ℝ)*raw (j-1) x-raw (j+1) x) x := by
    have he := ((hasDerivAt_id' x).pow j).mul (phi_deriv x)
    exact he.congr_deriv (by simp only [raw,pow_succ,Pi.pow_apply]; ring)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (show IntegrableOn (fun x => (j : ℝ)*raw (j-1) x-raw (j+1) x) (Ioi b)
      from (((int_raw (j-1)).const_mul (j : ℝ)).sub (int_raw (j+1))).integrableOn)
    (limit_raw j)
  rw [integral_sub (((int_raw (j-1)).const_mul (j : ℝ)).integrableOn)
    (int_raw (j+1)).integrableOn,integral_const_mul] at h
  rw [integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi]
  linarith

theorem moments (b : ℝ) :
    (∫ x in Ici b, raw 1 x) = φ b ∧
    (∫ x in Ici b, raw 2 x) = b*φ b+Q b ∧
    (∫ x in Ici b, raw 3 x) = (b^2+2)*φ b ∧
    (∫ x in Ici b, raw 4 x) = (b^3+3*b)*φ b+3*Q b := by
  have hz : (∫ x in Ici b,raw 0 x) = Q b := by simp [raw,Q]
  have h0 := recur 0 b
  have h1 := recur 1 b
  have h2 := recur 2 b
  have h3 := recur 3 b
  norm_num at h0 h1 h2 h3
  have r0 : raw 0 b = φ b := by simp [raw]
  have r1 : raw 1 b = b*φ b := by simp [raw]
  have r2 : raw 2 b = b^2*φ b := rfl
  have r3 : raw 3 b = b^3*φ b := rfl
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith
theorem mills (b : ℝ) : b*φ b/(1+b^2) ≤ Q b := by
  have h : (∫ x in Ici b, 2*b*raw 1 x) ≤ ∫ x in Ici b, raw 2 x+b^2*φ x := by
    apply integral_mono ((int_raw 1).const_mul (2*b)).integrableOn
      ((int_raw 2).add (int_phi.const_mul (b^2))).integrableOn
    intro x
    simp only [Pi.add_apply,raw,pow_one]
    linarith only [mul_nonneg (sq_nonneg (x-b)) (phi_pos x).le]
  rw [integral_const_mul, integral_add (int_raw 2).integrableOn
    (int_phi.const_mul (b^2)).integrableOn, integral_const_mul,(moments b).1,(moments b).2.1] at h
  apply (div_le_iff₀ (by positivity : 0 < 1+b^2)).mpr
  unfold Q at *
  linarith

theorem mills_upper (b : ℝ) : b*Q b ≤ φ b := by
  have h : (∫ x in Ici b, b*φ x) ≤ ∫ x in Ici b, raw 1 x := by
    apply integral_mono_ae (int_phi.const_mul b).integrableOn (int_raw 1).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [raw,pow_one]
    exact mul_le_mul_of_nonneg_right hx (phi_pos x).le
  rw [integral_const_mul,(moments b).1] at h
  exact h

theorem half : 1/2-2/5*(2/5) ≤ Q (2/5) := by
  have h0 : Q 0 = 1/2 := by
    unfold Q φ c
    rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_gaussian_Ioi]
    have h1 : 0 < √(π / (1/2)) := by positivity
    field_simp
  have hu : Icc (0:ℝ) (2/5) ∪ Ioi (2/5) = Ici 0 := by
    ext x
    simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
    constructor
    · rintro (h|h) <;> linarith
    · intro h; rcases le_total x (2/5) with he|he
      · exact Or.inl ⟨h,he⟩
      · rcases he.eq_or_lt with hh|hh
        · exact Or.inl ⟨h,hh.ge⟩
        · exact Or.inr hh
  have hd : Disjoint (Icc (0:ℝ) (2/5)) (Ioi (2/5)) :=
    Set.disjoint_left.mpr (fun x hx hy => (not_lt.mpr hx.2) hy)
  have hb : (∫ x in Icc (0:ℝ) (2/5), φ x) ≤ 2/5*(2/5) := by
    have he := integral_mono (int_phi.integrableOn (s := Icc (0:ℝ) (2/5)))
      (integrable_const (2/5)) phi_bound
    rw [integral_const,smul_eq_mul] at he
    simpa [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/5)] using he
  unfold Q at *
  rw [← hu,setIntegral_union hd measurableSet_Ioi int_phi.integrableOn int_phi.integrableOn] at h0
  rw [integral_Ici_eq_integral_Ioi]
  linarith

theorem exp392 : 50 < exp (98/25) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 98/25) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem phi_exp (x : ℝ) (n : ℕ) (k : ℕ)
    (hx : k*(98/25) ≤ (n : ℝ)*(1/2*x^2)) :
    (φ x)^n * 50^k ≤ (2/5)^n := by
  have h : (50:ℝ)^k ≤ (exp (1/2*x^2))^n := by
    rw [← exp_nat_mul]
    apply (pow_le_pow_left₀ (by norm_num) exp392.le k).trans
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr hx
  have he : φ x * exp (1/2*x^2) = c := by
    unfold φ
    rw [mul_assoc,← exp_add,show -(1/2)*x^2+1/2*x^2=0 by ring,exp_zero,mul_one]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg (phi_pos x).le n)).trans
  rw [← mul_pow,he]
  exact pow_le_pow_left₀ c_bounds.1.le c_bounds.2 _
theorem densities :
    φ (2/5) ≤ (2/5)/(1+(2/5)^2/2) ∧ φ (23/10) ≤ 3/100 ∧
    φ (14/5) ≤ 1/125 ∧ φ 4 ≤ 1/6250 ∧ φ 6 ≤ (2/5)/50^4 := by
  constructor
  · apply (le_div_iff₀ (by norm_num : 0 < (1 : ℝ)+(2/5)^2/2)).mpr
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 1+(2/5)^2/2 ≤ exp (1/2*(2/5)^2) by
        linarith only [Real.add_one_le_exp (1/2*(2/5)^2)]) (phi_pos _).le)
    unfold φ
    rw [mul_assoc,← exp_add,show -((1:ℝ)/2)*(2/5)^2+1/2*(2/5)^2=0 by ring,exp_zero,mul_one]
    exact c_bounds.2
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/100) h.le 3
    linarith only [hh,phi_exp (23/10) 3 2 (by norm_num)]
  constructor
  · linarith only [phi_exp (14/5) 1 1 (by norm_num)]
  constructor
  · linarith only [phi_exp 4 1 2 (by norm_num)]
  · linarith only [phi_exp 6 1 4 (by norm_num)]

def tilt (x : ℝ) := (4/5)*(x^2+1/4)*φ x
def ρ (x : ℝ) := ENNReal.ofReal (tilt x)
def μ : Measure ℝ := volume.withDensity ρ

theorem tilt_pos (x : ℝ) : 0 < tilt x := by
  unfold tilt
  have := phi_pos x
  positivity

theorem measurable_ρ : Measurable ρ := by
  unfold ρ tilt φ
  fun_prop

theorem transfer (F : ℝ → ℝ) (b : ℝ) :
    (∫ x in Ici b, F x ∂μ) = ∫ x in Ici b, tilt x*F x := by
  unfold μ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul measurable_ρ
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _ measurableSet_Ici]
  simp only [ρ, ENNReal.toReal_ofReal (tilt_pos _).le,smul_eq_mul]

theorem integrable_tilt (F : ℝ → ℝ) (h : Integrable (fun x => tilt x*F x)) :
    Integrable F μ := by
  unfold μ
  apply (integrable_withDensity_iff_integrable_smul' measurable_ρ
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  simpa only [ρ, ENNReal.toReal_ofReal (tilt_pos _).le,smul_eq_mul] using h

theorem mass (b : ℝ) :
    5/4*μ.real (Ici b) = b*φ b+5/4*Q b := by
  have h := transfer (fun _ => 1) b
  have he : (fun x => tilt x*1) = (fun x => 4/5*raw 2 x+1/5*φ x) := by
    ext x
    unfold tilt raw
    ring
  rw [he,integral_add ((int_raw 2).const_mul (4/5)).integrableOn
    (int_phi.const_mul (1/5)).integrableOn,integral_const_mul,integral_const_mul,
    (moments b).2.1,integral_const,smul_eq_mul,mul_one] at h
  have hs : (μ.restrict (Ici b)).real univ = μ.real (Ici b) := by simp [Measure.real]
  rw [hs] at h
  unfold Q at *
  linarith

theorem coeff :
    (fun x => tilt x*Slope.D x) = (fun x => 4/5*raw 3 x + 9/5*raw 1 x) := by
  ext x
  unfold tilt Slope.D raw
  have h : x^2+1/4 ≠ 0 := by positivity
  field_simp
  ring

theorem dmoment (b : ℝ) :
    5/4*(∫ x in Ici b, Slope.D x ∂μ) = (b^2+17/4)*φ b := by
  rw [transfer,coeff,integral_add ((int_raw 3).const_mul (4/5)).integrableOn
    ((int_raw 1).const_mul (9/5)).integrableOn,integral_const_mul,integral_const_mul,
    (moments b).2.2.1,(moments b).1]
  ring

theorem coeff2 :
    (fun x => tilt x*x^2) = (fun x => 4/5*raw 4 x + 1/5*raw 2 x) := by
  ext x
  unfold tilt raw
  ring

theorem tail : (∫ x in Ici 6, x^2 ∂μ) ≤ 1/25000 := by
  rw [transfer,coeff2,integral_add ((int_raw 4).const_mul (4/5)).integrableOn
    ((int_raw 2).const_mul (1/5)).integrableOn,integral_const_mul,integral_const_mul,
    (moments 6).2.2.2,(moments 6).2.1]
  linarith only [mills_upper 6,densities.2.2.2.2]
theorem reflection : MeasurePreserving (fun x : ℝ => -x) μ μ := by
  refine ⟨measurable_neg,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  unfold μ
  rw [withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) hs measurable_ρ measurable_neg
  rw [Measure.map_neg_eq_self] at h
  simpa [ρ,tilt,φ] using h.symm

theorem probability : IsProbabilityMeasure μ := by
  have h0 : Q 0 = 1/2 := by
    unfold Q φ c
    rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_gaussian_Ioi]
    have h1 : 0 < √(π / (1/2)) := by positivity
    field_simp
  have hm : (μ (Ici 0)).toReal = 1/2 := by
    have h := mass 0
    rw [measureReal_def] at h
    linarith
  have hn : μ (Ici 0) ≠ ⊤ := by
    intro e
    rw [e, ENNReal.toReal_top] at hm
    norm_num at hm
  have hz : μ ({0} : Set ℝ) = 0 :=
    withDensity_absolutelyContinuous volume ρ (measure_singleton _)
  have he : Ioi (0:ℝ) ∪ {0} = Ici (0:ℝ) := by
    ext x; simp [le_iff_lt_or_eq,eq_comm]
  have hz' : μ (Ioi 0) = μ (Ici 0) := by
    have hdis : Disjoint (Ioi (0:ℝ)) {0} := by simp
    rw [← he,measure_union hdis (measurableSet_singleton _),hz,add_zero]
  have hi : μ (Iio 0) = μ (Ici 0) := by
    have he' : (fun x : ℝ => -x) ⁻¹' (Ioi 0) = Iio 0 := by ext x; simp
    rw [← hz',← he']
    exact reflection.measure_preimage measurableSet_Ioi.nullMeasurableSet
  have he' : Iio (0:ℝ) ∪ Ici 0 = univ := by ext x; simp
  have hdis : Disjoint (Iio (0:ℝ)) (Ici 0) := Set.disjoint_left.mpr
    (fun x hx hy => (not_lt.mpr (show 0 ≤ x from hy)) (show x < 0 from hx))
  constructor
  rw [← he',measure_union hdis measurableSet_Ici,hi,← ENNReal.toReal_eq_one_iff,
    ENNReal.toReal_add hn hn,hm]
  norm_num

theorem gaussian : Slope.Moments μ φ Q := by
  have hD : Integrable Slope.D μ := by
    apply integrable_tilt
    rw [coeff]
    exact ((int_raw 3).const_mul _).add ((int_raw 1).const_mul _)
  have hZ : Integrable (fun z : ℝ => z^2) μ := by
    apply integrable_tilt
    rw [coeff2]
    exact ((int_raw 4).const_mul _).add ((int_raw 2).const_mul _)
  exact ⟨reflection,hD,hZ,fun b _ => mass b,fun b _ => dmoment b,tail,half,
    fun b _ => mills b,densities.1,densities.2.1,densities.2.2.1,densities.2.2.2.1⟩

/-- The exterior comparison with the actual tilted normal measure. -/
theorem separated {m H : ℝ → ℝ} {e epp n : ℝ}
    (hm : Monotone m) (hb : ∀ z, m z ∈ Icc (-Slope.W) Slope.W)
    (hi : Integrable H μ)
    (law : ∀ᵐ z ∂μ, Slope.Insertion (18/5) (19/4) z (m z) (H z))
    (repr : epp + 5/4*e = 2-4*n-(5/4)*(∫ z, H z ∂μ)) :
    2-4*n-1/25 ≤ epp+5/4*e := by
  let _ := probability
  exact Slope.separation gaussian hm hb hi law repr

end
end NormalTail
