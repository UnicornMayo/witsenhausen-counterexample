import NormalTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sharp Gaussian knots for the exterior replacement cost. -/
noncomputable section
namespace AppendixD.Gap
open Real MeasureTheory Set NormalTail
open Slope (D increasing)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def W : ℝ := 1.17
def T (k d : ℝ) := k-d-W^2/(4*(k+d))

lemma mill4 (b : ℝ) : b*(b^2+5)*φ b ≤ (b^4+6*b^2+3)*Q b := by
  have h : (∫ x in Ici b, 4*b*raw 3 x+4*b^3*raw 1 x) ≤
      ∫ x in Ici b, raw 4 x+6*b^2*raw 2 x+b^4*φ x := by
    apply integral_mono (((int_raw 3).const_mul (4*b)).add ((int_raw 1).const_mul (4*b^3))).integrableOn
      (((int_raw 4).add ((int_raw 2).const_mul (6*b^2))).add (int_phi.const_mul (b^4))).integrableOn
    intro x
    simp only [Pi.add_apply,raw,pow_one]
    linarith only [mul_nonneg (pow_nonneg (sq_nonneg (x-b)) 2) (phi_pos x).le]
  have hi : Integrable (fun x => raw 4 x+6*b^2*raw 2 x) volume := (int_raw 4).add ((int_raw 2).const_mul _)
  rw [integral_add ((int_raw 3).const_mul _).integrableOn ((int_raw 1).const_mul _).integrableOn,
    integral_add hi.integrableOn (int_phi.const_mul _).integrableOn,
    integral_add (int_raw 4).integrableOn ((int_raw 2).const_mul _).integrableOn] at h
  simp only [integral_const_mul,(moments b).1,(moments b).2.1,(moments b).2.2.1,
    (moments b).2.2.2] at h
  unfold Q at *
  linarith only [h]

lemma c_le : c ≤ 0.399 := by
  unfold c
  apply (div_le_iff₀ (by positivity : 0 < √(π / (1/2)))).mpr
  have h := Real.sq_sqrt (show 0 ≤ π/(1/2) by positivity)
  nlinarith [pi_gt_d4,Real.sqrt_nonneg (π / (1/2))]

lemma f_le (x : ℝ) : φ x ≤ 0.399 :=
  (mul_le_of_le_one_right c_bounds.1.le
    (exp_le_one_iff.mpr (by nlinarith : -(1/2)*x^2 ≤ 0))).trans c_le

lemma small : 1/2-0.399*0.403 ≤ Q 0.403 := by
  have h0 : Q 0 = 1/2 := by
    unfold Q φ c
    rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_gaussian_Ioi]
    have h1 : 0 < √(π / (1/2)) := by positivity
    field_simp
  have hu : Icc (0:ℝ) (0.403) ∪ Ioi (0.403) = Ici 0 := by
    ext x
    simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
    constructor
    · rintro (h|h) <;> linarith
    · intro h; rcases le_total x (0.403) with he|he
      · exact Or.inl ⟨h,he⟩
      · rcases he.eq_or_lt with hh|hh
        · exact Or.inl ⟨h,hh.ge⟩
        · exact Or.inr hh
  have hd : Disjoint (Icc (0:ℝ) (0.403)) (Ioi (0.403)) :=
    Set.disjoint_left.mpr (fun x hx hy => (not_lt.mpr hx.2) hy)
  have hb : (∫ x in Icc (0:ℝ) (0.403), φ x) ≤ 0.403*0.399 := by
    have he := integral_mono (int_phi.integrableOn (s := Icc (0:ℝ) (0.403)))
      (integrable_const (0.399)) f_le
    rw [integral_const,smul_eq_mul] at he
    simpa [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 0.403)] using he
  unfold Q at *
  rw [← hu,setIntegral_union hd measurableSet_Ioi int_phi.integrableOn int_phi.integrableOn] at h0
  rw [integral_Ici_eq_integral_Ioi]
  linarith

lemma f_numeric {b B : ℝ} (h : 0 < B) (n : ℕ) (v : ℝ)
    (hv : 0 ≤ v) (he : n+v = 1/2*b^2)
    (hr : 0.399 ≤ B*(2.7182^n*(1+v+v^2/2+v^3/6+v^4/24+v^5/120+v^6/720))) :
    φ b ≤ B := by
  have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7182 by norm_num)
    (show 2.7182 ≤ exp 1 by linarith [exp_one_gt_d9]) n
  rw [← exp_nat_mul,mul_one] at h1
  have h2 := sum_le_exp_of_nonneg hv 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h2
  have h3 := mul_le_mul h1 h2 (by positivity) (exp_pos _).le
  rw [← exp_add,he] at h3
  apply le_of_mul_le_mul_right _ (exp_pos (1/2*b^2))
  rw [φ,mul_assoc,← exp_add,show -(1/2)*b^2+1/2*b^2=0 by ring,exp_zero,mul_one]
  linarith only [mul_le_mul_of_nonneg_left h3 h.le,hr,c_le]

lemma f1 : φ 2.815 ≤ 0.00760 := f_numeric (by norm_num) 3 (2.815^2/2-3)
  (by norm_num) (by norm_num) (by norm_num)
lemma f2 : φ 2.372 ≤ 0.024 := f_numeric (by norm_num) 2 (2.372^2/2-2)
  (by norm_num) (by norm_num) (by norm_num)
lemma f3 : φ 0.403 ≤ 0.36791 := f_numeric (by norm_num) 0 (0.403^2/2)
  (by norm_num) (by norm_num) (by norm_num)
lemma f4 : φ 4.15 ≤ 0.000073 := f_numeric (by norm_num) 8 (4.15^2/2-8)
  (by norm_num) (by norm_num) (by norm_num)
lemma f5 : φ 2.83 ≤ 0.00728 := f_numeric (by norm_num) 4 (2.83^2/2-4)
  (by norm_num) (by norm_num) (by norm_num)

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
def J (μ : Measure ℝ) (k d : ℝ) := (5/4)*(∫ z, Branch.loss k W (D z) d ∂μ)

omit [IsProbabilityMeasure μ] in
/-- The integrated charge has a convex dependence on displacement.
This supplies the first field of Inputs. -/
theorem convex_J {k l d r : ℝ} (hd : l ≤ d) (hr : d ≤ r)
    (hi : ∀ x, Integrable (fun z => Branch.loss k W (D z) x) μ) :
    (r-l)*J μ k d ≤ (r-d)*J μ k l + (d-l)*J μ k r := by
  have ep (z : ℝ) :
      (r-l)*Branch.loss k W (D z) d ≤
      (r-d)*Branch.loss k W (D z) l + (d-l)*Branch.loss k W (D z) r := by
    unfold Branch.loss
    rcases le_total (Branch.raw k W (D z) d) 0 with h|h
    · rw [max_eq_left h,mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (le_max_left _ _))
        (mul_nonneg (sub_nonneg.mpr hd) (le_max_left _ _))
    rw [max_eq_right h]
    apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hr))
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hd)))
    unfold Branch.raw
    linarith only [mul_nonneg (sub_nonneg.mpr (hd.trans hr))
      (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hd))]
  have hi' := integral_mono ((hi d).const_mul (r-l))
    (((hi l).const_mul (r-d)).add ((hi r).const_mul (d-l))) ep
  simp only [Pi.add_apply,integral_add ((hi l).const_mul (r-d)) ((hi r).const_mul (d-l)),
    integral_const_mul] at hi'
  unfold J
  linarith only [hi']

structure Fee (μ : Measure ℝ) (k : ℝ) (d : ℝ → ℝ) : Prop where
  sep : 2*W < k
  range (z : ℝ) : d z ∈ Icc 0 W
  order : Antitone d
  square : Integrable (fun z => (d z)^2) μ
  first : Integrable (fun z => Branch.loss k W (D z) (d z)) μ
  second : Integrable (fun z => Branch.loss k W (D z.1) (d z.2)) (μ.prod μ)

/-- The observation measure here is the probability measure with density
qφ/(5/4). Reflect observations for a left exterior. -/
theorem charge {d : ℝ → ℝ} {k a : ℝ} (h : Fee μ k d)
    (bound : ∀ x, 0 ≤ x → x ≤ W → J μ k x - (5/4)*x^2 ≤ a) :
    (5/4)*(∫ z, Branch.loss k W (D z) (d z) ∂μ) ≤
      a + (5/4)*(∫ z, (d z)^2 ∂μ) := by
  have ex := Branch.independent_loss h.sep h.range increasing h.order h.first h.second
  rw [integral_prod_symm _ h.second] at ex
  have hc : (∫ y, (5/4)*(∫ z, Branch.loss k W (D z) (d y) ∂μ) ∂μ) ≤
      (∫ y, a + (5/4)*(d y)^2 ∂μ) := by
    apply integral_mono (h.second.integral_prod_right.const_mul (5/4))
      ((integrable_const _).add (h.square.const_mul (5/4)))
    intro y
    exact sub_le_iff_le_add.mp (bound (d y) (h.range y).1 (h.range y).2)
  rw [integral_const_mul,integral_add (integrable_const _) (h.square.const_mul (5/4)),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hc
  exact (mul_le_mul_of_nonneg_left ex (by norm_num : (0:ℝ) ≤ 5/4)).trans hc

/-- The two tail moments used on the right of the threshold. -/
theorem upper_tail {k d b f Q : ℝ} (hk : 2*W < k) (hd : 0 ≤ d) (hb : D b ≤ T k d)
    (hi : Integrable (fun z => Branch.loss k W (D z) d) μ)
    (hD : Integrable D μ)
    (mass : 5/4*μ.real (Ici b) = b*f+5/4*Q)
    (moment : 5/4*(∫ z in Ici b, D z ∂μ) = (b^2+17/4)*f) :
    J μ k d ≤ (k+d)*((b^2+17/4-b*D b)*f-5/4*D b*Q) := by
  have hkd : 0 < k+d := by unfold W at hk; linarith
  have he (z : ℝ) : Branch.raw k W (D z) d = (k+d)*(D z-T k d) := by
    have hy := div_mul_cancel₀ (W^2) (show 4*(k+d) ≠ 0 by positivity)
    unfold Branch.raw T
    linarith only [hy]
  have hs : (∫ z, Branch.loss k W (D z) d ∂μ) ≤
      (∫ z, (Ici b).indicator (fun y => (k+d)*(D y-D b)) z ∂μ) := by
    have hint : Integrable (fun y => (k+d)*(D y-D b)) μ :=
      (hD.sub (integrable_const (D b))).const_mul _
    apply integral_mono hi (hint.indicator measurableSet_Ici)
    intro z
    simp only [Branch.loss,he]
    by_cases h : z ∈ Ici b
    · rw [indicator_of_mem h]
      exact max_le (mul_nonneg hkd.le (sub_nonneg.mpr (increasing h)))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hkd.le)
    · rw [indicator_of_notMem h]
      exact max_le le_rfl (mul_nonpos_of_nonneg_of_nonpos hkd.le
        (sub_nonpos.mpr ((increasing (lt_of_not_ge h).le).trans hb)))
  rw [integral_indicator measurableSet_Ici, integral_const_mul, integral_sub
    (show Integrable D (μ.restrict (Ici b)) from hD.integrableOn)
    (integrable_const _), integral_const, smul_eq_mul] at hs
  have hm : (μ.restrict (Ici b)).real univ = μ.real (Ici b) := by simp [Measure.real]
  rw [hm] at hs
  unfold J
  linarith only [hs,congrArg (fun a => (k+d)*a) moment,
    congrArg (fun a => (k+d)*D b*a) mass]

theorem integrable_loss {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {X d : Ω → ℝ} {M : ℝ} (k : ℝ) (hX : Measurable X) (hd : Measurable d)
    (hi : Integrable X ν) (hb : ∀ z, |d z| ≤ M) :
    Integrable (fun z => Branch.loss k W (X z) (d z)) ν := by
  apply Integrable.mono' ((hi.abs.const_mul (|k|+M)).add (integrable_const (W^2/4+M^2)))
  · apply Measurable.aestronglyMeasurable
    unfold Branch.loss Branch.raw
    fun_prop
  refine Filter.Eventually.of_forall ?_
  intro z
  have h0 := (abs_nonneg _).trans (hb z)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Branch.loss k W (X z) (d z) from le_max_left _ _)]
  simp only [Pi.add_apply,Branch.loss,Branch.raw]
  have hp := pow_le_pow_left₀ (abs_nonneg (d z)) (hb z) 2
  rw [sq_abs] at hp
  apply max_le (by positivity)
  have hx : (k+d z)*X z ≤ (|k|+M)*|X z| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hb z])) (abs_nonneg _)
  linarith only [hx,hp,sq_nonneg k]

theorem gap {d : ℝ → ℝ} {k : ℝ} (hD : Integrable D μ) (hk : 2*W < k)
    (hd : ∀ z, d z ∈ Icc 0 W) (ha : Antitone d) : Fee μ k d := by
  have hb (z : ℝ) : |d z| ≤ W := by simpa only [abs_of_nonneg (hd z).1] using (hd z).2
  refine ⟨hk,hd,ha,?_,integrable_loss k increasing.measurable ha.measurable hD hb,
    integrable_loss k (increasing.measurable.comp measurable_fst)
      (ha.measurable.comp measurable_snd) (hD.comp_fst μ) (fun z => hb z.2)⟩
  apply Integrable.mono' (integrable_const (W^2))
  · have := ha.measurable
    fun_prop
  refine Filter.Eventually.of_forall ?_
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hd z).1 (hd z).2 _


end

local instance : IsProbabilityMeasure NormalTail.μ := probability

lemma knot {k d b : ℝ} (hk : 2*W < k) (hd : 0 ≤ d) (hb : D b ≤ T k d) :
    J NormalTail.μ k d ≤ (k+d)*((b^2+17/4-b*D b)*φ b - 5/4*D b*Q b) :=
  upper_tail hk hd hb
    (integrable_loss k increasing.measurable measurable_const gaussian.hD
      (M := |d|) (fun _ => le_rfl)) gaussian.hD (mass b) (dmoment b)

lemma knots :
    J μ (18/5) 0 ≤ 0.025 ∧ J μ (18/5) (1/3) ≤ 0.083 ∧ J μ (18/5) W ≤ 1.31 ∧
    J μ (19/4) 0 ≤ 0.0004 ∧ J μ (19/4) W ≤ 0.040 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_trans (knot (b:=2.815) (by norm_num [W]) (by norm_num) (by norm_num [W,D,T]))
    unfold D
    linarith only [f1,mill4 2.815]
  · apply le_trans (knot (b:=2.372) (by norm_num [W]) (by norm_num) (by norm_num [W,D,T]))
    unfold D
    linarith only [f2,mill4 2.372]
  · apply le_trans (knot (b:=0.403) (by norm_num [W]) (by norm_num [W]) (by norm_num [W,D,T]))
    unfold D W
    linarith only [f3,small]
  · apply le_trans (knot (b:=4.15) (by norm_num [W]) (by norm_num) (by norm_num [W,D,T]))
    unfold D
    linarith only [f4,mill4 4.15]
  · apply le_trans (knot (b:=2.83) (by norm_num [W]) (by norm_num [W]) (by norm_num [W,D,T]))
    unfold D W
    linarith only [f5,mill4 2.83]

lemma conv {k l d r : ℝ} (hl : l ≤ d) (hr : d ≤ r) :
    (r-l)*J μ k d ≤ (r-d)*J μ k l + (d-l)*J μ k r :=
  convex_J hl hr (fun x => integrable_loss k increasing.measurable measurable_const gaussian.hD
    (M := |x|) (fun _ => le_rfl))

lemma sharp {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ W) :
    J μ (18/5) d - 5/4*d^2 ≤ 0.0311 ∧ J μ (19/4) d - 5/4*d^2 ≤ 0.0007 := by
  obtain ⟨a,b,c,e,g⟩ := knots
  constructor
  · rcases le_total d (1/3) with hd|hd
    · exact Slope.chord_cost (h := 0.174) (a := 0.025) hl hd (by norm_num)
        (by linarith) (by linarith) (conv hl hd) (by norm_num)
    · let h : ℝ := (1.31-0.083)/(1.17-1/3)
      exact Slope.chord_cost (h := h) (a := 0.083-h/3) hd hu (by norm_num [W])
        (by linarith) (by unfold h; unfold W at *; linarith)
        (conv hd hu) (by norm_num [h])
  · exact Slope.chord_cost (h := 0.034) (a := 0.0004) hl hu (by norm_num [W])
      (by linarith) (by unfold W at *; linarith) (conv hl hu) (by norm_num)

#print axioms sharp
end AppendixD.Gap
