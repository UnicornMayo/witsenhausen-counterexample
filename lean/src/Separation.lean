import Branch
import Slope

/-! Appendix D.3. Keep the isolated group variance, exterior replacement
and two-draw exchange separate from the Gaussian tail inputs. -/

open Set MeasureTheory
namespace Slope
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Here m is the isolated posterior mean measured from the midpoint of
the interval, not from the action being tested. The two identities for n
come from averaging the conditional variance and the Gaussian score. -/
theorem isolated {m u : ℝ → ℝ} {w n : ℝ}
    (hu : Integrable u μ) (hm : Integrable (fun z => z*m z) μ)
    (hz : Integrable (fun z => z^2) μ)
    (hv : ∀ z, u z + (m z)^2 ≤ w^2/4)
    (av : (∫ z, u z ∂μ) = n) (cov : (∫ z, z*m z ∂μ) = n)
    (unit : (∫ z, z^2 ∂μ) = 1) :
    4*(n+n^2) ≤ w^2 := by
  have hs : (∫ z, u z + 2*n*(z*m z) - n^2*z^2 ∂μ) ≤
      ∫ _z, w^2/4 ∂μ := by
    apply integral_mono ((hu.add (hm.const_mul (2*n))).sub (hz.const_mul (n^2)))
      (integrable_const _)
    intro z
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith only [hv z,sq_nonneg (m z-n*z)]
  have hh : Integrable (fun z => u z + 2*n*(z*m z)) μ := hu.add (hm.const_mul (2*n))
  rw [integral_sub hh (hz.const_mul (n^2))] at hs
  simp only [integral_add hu (hm.const_mul (2*n)),integral_const_mul,
    av,cov,unit,integral_const,probReal_univ,one_smul] at hs
  linarith

/-- The incoming exterior conditional law can mix both sides. The old
conditional mean m is measured from the action being tested. -/
theorem exterior {m u X w k l θ : ℝ}
    (hw : 0 ≤ w) (hm : -w ≤ m) (hm' : m ≤ w) (hv : u ≤ w^2/4)
    (hk : 2*w ≤ k) (hl : 2*w ≤ l) (hθ : θ ∈ Icc (0:ℝ) 1)
    (supp : ∀ᵐ y ∂μ, k ≤ y ∨ l ≤ -y)
    (hi : Integrable (fun y => y*(y-X)) μ) :
    θ*(u+m^2-X*m-(∫ y, y*(y-X) ∂μ)) ≤
      Branch.loss k w X (max 0 (-m)) + (max 0 (X/2-k))^2 +
      (Branch.loss l w (-X) (max 0 m) + (max 0 (-X/2-l))^2) := by
  let r := Branch.loss k w X (max 0 (-m)) + (max 0 (X/2-k))^2
  let s := Branch.loss l w (-X) (max 0 m) + (max 0 (-X/2-l))^2
  have hr : 0 ≤ r := add_nonneg (le_max_left _ _) (sq_nonneg _)
  have hs : 0 ≤ s := add_nonneg (le_max_left _ _) (sq_nonneg _)
  have he : (∫ _y, u+m^2-X*m-(r+s) ∂μ) ≤ ∫ y, y*(y-X) ∂μ := by
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [supp] with y hy
    rcases hy with hy|hy
    · have e : u+m^2-X*m-y*(y-X) ≤ r := replacement hw hm' hv hk hy
      linarith
    · have e := replacement (X := -X) hw (show -m ≤ w by linarith) hv hl hy
      rw [neg_neg] at e
      unfold s Branch.loss Branch.raw at *
      linarith
  rw [integral_const,probReal_univ,one_smul] at he
  exact (mul_le_mul_of_nonneg_left (by linarith : u+m^2-X*m-(∫ y, y*(y-X) ∂μ) ≤ r+s)
    hθ.1).trans (mul_le_of_le_one_left (add_nonneg hr hs) hθ.2)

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

structure Gap (μ : Measure ℝ) (k : ℝ) (d : ℝ → ℝ) : Prop where
  sep : 2*W < k
  range (z : ℝ) : d z ∈ Icc 0 W
  order : Antitone d
  square : Integrable (fun z => (d z)^2) μ
  first : Integrable (fun z => Branch.loss k W (D z) (d z)) μ
  second : Integrable (fun z => Branch.loss k W (D z.1) (d z.2)) (μ.prod μ)

/-- The observation measure here is the probability measure with density
qφ/(5/4). Reflect observations for a left exterior. -/
theorem charge {d : ℝ → ℝ} {k a : ℝ} (h : Gap μ k d)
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

/-- Apply the comparison at the maximum slope, with the largest admissible
variance n. The four bounds on n, e, epp are independent of where their
extrema are attained. -/
theorem slope {p e epp n P : ℝ}
    (h0 : 0 ≤ p) (hp : p*(2/25+epp) ≤ 2/25)
    (hP : P ∈ Icc (0 : ℝ) (17/100))
    (hdiam : 4*(n+n^2) ≤ (219/25*min p (33/250))^2)
    (hcurv : 2-4*n-1/25 ≤ epp + 5/4*e)
    (he : e ≤ 3/10) (hmove : e ≤ P + p*(22/5)^2/25)
    (hiso : p < 3/50 → 4*n ≤ 35*p^2) :
    p < (31/25+P)/30 := by
  have h := coarse hdiam (show p*(51/25-3/8-4*n) ≤ 2/25 from
    (mul_le_mul_of_nonneg_left (by linarith only [he,hcurv]) h0).trans hp)
  exact fine hP.1 hP.2 h.le
    ((mul_le_mul_of_nonneg_left (by linarith only [hiso h,hmove,h0,hcurv]) h0).trans hp)
def right (m : ℝ → ℝ) (z : ℝ) := max 0 (-m z)
def left (m : ℝ → ℝ) (z : ℝ) := max 0 (m (-z))
def extra (k z : ℝ) := (max 0 (D z/2-k))^2
def side (k : ℝ) (d : ℝ → ℝ) (z : ℝ) :=
  Branch.loss k W (D z) (d z) - (d z)^2 + extra k z

/-- A fraction θ of the isolated posterior is replaced by a probability
law ρ supported beyond the two prescribed gaps. The quantity L includes
the square from the isolated kernel. -/
def Insertion (k l z m L : ℝ) : Prop :=
  ∃ (u θ : ℝ) (ρ : Measure ℝ), IsProbabilityMeasure ρ ∧
    u ≤ W^2/4 ∧ θ ∈ Icc (0:ℝ) 1 ∧
    (∀ᵐ y ∂ρ, k ≤ y ∨ l ≤ -y) ∧ Integrable (fun y => y*(y-D z)) ρ ∧
    L = θ*(u+m^2-D z*m-(∫ y, y*(y-D z) ∂ρ))-m^2

theorem split {k l z H : ℝ} {m : ℝ → ℝ}
    (h₁ : -W ≤ m z) (h₂ : m z ≤ W)
    (hk : 2*W ≤ k) (hl : 2*W ≤ l) (h : Insertion k l z (m z) H) :
    H ≤ side k (right m) z + side l (left m) (-z) := by
  obtain ⟨u,θ,ρ,hρ,hu,hθ,hs,hi,he⟩ := h
  have hw := exterior (by norm_num [W]) h₁ h₂ hu hk hl hθ hs hi
  have hd : D (-z) = -(D z) := by unfold D; rw [neg_sq]; ring
  have hm : (max 0 (-m z))^2 + (max 0 (m z))^2 = (m z)^2 := by
    rcases le_total 0 (m z) with h|h
    · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h]; ring
    · rw [max_eq_right (neg_nonneg.mpr h),max_eq_left h]; ring
  unfold side extra right left
  rw [hd,neg_neg]
  linarith only [he,hm,hw]

theorem oriented {d : ℝ → ℝ} {k a : ℝ} (h : Gap μ k d) (ht : Integrable (extra k) μ)
    (bound : ∀ x, 0 ≤ x → x ≤ W → J μ k x - (5/4)*x^2 ≤ a) :
    Integrable (side k d) μ ∧
    (5/4)*(∫ z, side k d z ∂μ) ≤ a+(5/4)*(∫ z, extra k z ∂μ) := by
  have he : Integrable (fun z => Branch.loss k W (D z) (d z) - (d z)^2) μ :=
    h.first.sub h.square
  refine ⟨he.add ht,?_⟩
  unfold side
  rw [integral_add he ht, integral_sub h.first h.square]
  linarith only [charge h bound]

/-- The curvature bound from the signed-kernel identity, with arbitrary
exterior sharing fractions and arbitrary exterior conditional laws. -/
theorem posterior {f Q m H : ℝ → ℝ} {e epp n : ℝ}
    (sym : MeasurePreserving (fun z : ℝ => -z) μ μ)
    (h : Inputs (J μ) f Q)
    (hr : Gap μ (18/5) (right m)) (hs : Gap μ (19/4) (left m))
    (h₁ : Integrable (extra (18/5)) μ) (h₂ : Integrable (extra (19/4)) μ)
    (ht : (5/4)*((∫ z, extra (18/5) z ∂μ)+(∫ z, extra (19/4) z ∂μ)) ≤ 1/10000)
    (hi : Integrable H μ)
    (law : ∀ᵐ z ∂μ, Insertion (18/5) (19/4) z (m z) (H z))
    (repr : epp + 5/4*e = 2-4*n-(5/4)*(∫ z, H z ∂μ)) :
    2-4*n-1/25 ≤ epp+5/4*e := by
  obtain ⟨ri,r⟩ := oriented hr h₁ (a := 37/1000) (fun _ h0 h1 => (gap_cost h h0 h1).1)
  obtain ⟨si,s⟩ := oriented hs h₂ (a := 2/1000) (fun _ h0 h1 => (gap_cost h h0 h1).2)
  have rev : Integrable (fun z => side (19/4) (left m) (-z)) μ :=
    (sym.integrable_comp si.aestronglyMeasurable).mpr si
  have hb : (∫ z, H z ∂μ) ≤
      ∫ z, side (18/5) (right m) z + side (19/4) (left m) (-z) ∂μ := by
    apply integral_mono_ae hi (ri.add rev)
    filter_upwards [law] with z hz
    have h0 : -m z ≤ W := (le_max_right _ _).trans (hr.range z).2
    have h1 : m z ≤ W := by
      have hu := (hs.range (-z)).2
      unfold left at hu
      rw [neg_neg] at hu
      exact (le_max_right _ _).trans hu
    exact split (by linarith only [h0]) h1 hr.sep.le hs.sep.le hz
  have hy : MeasurableEmbedding (fun z : ℝ => -z) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [integral_add ri rev,sym.integral_comp hy] at hb
  linarith only [r,s,hb,ht,repr]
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
    (hd : ∀ z, d z ∈ Icc 0 W) (ha : Antitone d) : Gap μ k d := by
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

omit [IsProbabilityMeasure μ] in
theorem small_tail {k : ℝ} (hk : 18/5 ≤ k) (hz : Integrable (fun z : ℝ => z^2) μ)
    (hm : (∫ z in Ici 6, z^2 ∂μ) ≤ 1/25000) :
    Integrable (extra k) μ ∧ (∫ z, extra k z ∂μ) ≤ 1/25000 := by
  have ht := hz.indicator (measurableSet_Ici (a := 6))
  have he (z : ℝ) : extra k z ≤ (Ici 6).indicator (fun z : ℝ => z^2) z := by
    unfold extra
    by_cases h : z ∈ Ici (6:ℝ)
    · rw [indicator_of_mem h]
      have hp : 6 ≤ z := h
      have hd : D z ≤ 2*z := by
        have hc : 2*z/(z^2+1/4) ≤ z := by
          apply (div_le_iff₀ (by positivity : 0 < z^2+1/4)).mpr
          nlinarith [mul_nonneg (show 0 ≤ z^2-2 by nlinarith) (show 0 ≤ z by linarith)]
        unfold D
        linarith
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by linarith) (by linarith)) 2
    · have hz' : z ≤ 6 := (lt_of_not_ge h).le
      have hb := increasing hz'
      have h6 : D 6 ≤ 36/5 := by norm_num [D]
      rw [indicator_of_notMem h,max_eq_left (show D z/2-k ≤ 0 by linarith)]
      norm_num
  have hi : Integrable (extra k) μ := by
    apply Integrable.mono' ht
    · unfold extra
      have := increasing.measurable
      fun_prop
    refine Filter.Eventually.of_forall ?_
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ extra k z from sq_nonneg _)]
    exact he z
  refine ⟨hi, (integral_mono hi ht he).trans ?_⟩
  rw [integral_indicator measurableSet_Ici]
  exact hm
/-- For the application μ has density (4/5)(z²+1/4)φ, f = φ, and Q is
the standard normal upper tail. The first two tail formulas are moments
of order at most three against φ. The last uses the fourth moment. -/
structure Moments (μ : Measure ℝ) (f Q : ℝ → ℝ) : Prop where
  sym : MeasurePreserving (fun z : ℝ => -z) μ μ
  hD : Integrable D μ
  hZ : Integrable (fun z : ℝ => z^2) μ
  mass (b : ℝ) : 0 ≤ b → 5/4*μ.real (Ici b) = b*f b+5/4*Q b
  moment (b : ℝ) : 0 ≤ b → 5/4*(∫ z in Ici b, D z ∂μ) = (b^2+17/4)*f b
  tail : (∫ z in Ici 6, z^2 ∂μ) ≤ 1/25000
  half : 1/2-2/5*(2/5) ≤ Q (2/5)
  mills (b : ℝ) : 0 < b → b*f b/(1+b^2) ≤ Q b
  density0 : f (2/5) ≤ (2/5)/(1+(2/5)^2/2)
  density1 : f (23/10) ≤ 3/100
  density2 : f (14/5) ≤ 1/125
  density3 : f 4 ≤ 1/6250

theorem inputs {f Q : ℝ → ℝ} (h : Moments μ f Q) : Inputs (J μ) f Q := by
  have hi (k x : ℝ) : Integrable (fun z => Branch.loss k W (D z) x) μ :=
    integrable_loss k increasing.measurable measurable_const h.hD (M := |x|) (fun _ => le_rfl)
  exact ⟨fun k _ _ _ _ hd hr _ _ => convex_J hd hr (hi k),
    fun k d b hk hd _ hb ht => upper_tail hk hd ht (hi k d) h.hD (h.mass b hb) (h.moment b hb),
    h.half,h.mills,h.density0,h.density1,h.density2,h.density3⟩

/-- With only the moments of the tilted Gaussian left as analytic inputs,
the new curvature estimate holds for any increasing isolated posterior
mean in the group interval and any posterior addition beyond the gaps. -/
theorem separation {f Q m H : ℝ → ℝ} {e epp n : ℝ} (h : Moments μ f Q)
    (hm : Monotone m) (hb : ∀ z, m z ∈ Icc (-W) W) (hi : Integrable H μ)
    (law : ∀ᵐ z ∂μ, Insertion (18/5) (19/4) z (m z) (H z))
    (repr : epp + 5/4*e = 2-4*n-(5/4)*(∫ z, H z ∂μ)) :
    2-4*n-1/25 ≤ epp+5/4*e := by
  have hr : Gap μ (18/5) (right m) := by
    apply gap h.hD (by norm_num [W])
    · intro z
      exact ⟨le_max_left _ _, max_le (by norm_num [W]) (by linarith only [(hb z).1])⟩
    · exact fun _ _ ht => max_le_max le_rfl (neg_le_neg (hm ht))
  have hs : Gap μ (19/4) (left m) := by
    apply gap h.hD (by norm_num [W])
    · intro z
      exact ⟨le_max_left _ _, max_le (by norm_num [W]) (hb (-z)).2⟩
    · exact fun _ _ ht => max_le_max le_rfl (hm (neg_le_neg ht))
  obtain ⟨h₁,r⟩ := small_tail (k := 18/5) le_rfl h.hZ h.tail
  obtain ⟨h₂,s⟩ := small_tail (k := 19/4) (by norm_num) h.hZ h.tail
  exact posterior h.sym (inputs h) hr hs h₁ h₂ (by linarith only [r,s]) hi law repr

end
end Slope
