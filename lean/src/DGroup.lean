import DRecognize
import DMeans

noncomputable section
namespace AppendixD
open AppendixA Set MeasureTheory
open Bayes (group source group_prob group_id group_interior actionVar stateVar momentP momentN)
set_option maxHeartbeats 1500000
variable {S g : ℝ → ℝ} {y L U x s t z a b p : ℝ}

def groupMean (S : ℝ → ℝ) (L U : ℝ) := ∫ x, S x ∂group L U

theorem Segment.mean_bounds (h : Segment S g y L U) (hS : Response S g)
    (hb : ∀ x ∈ Icc L U, |branch g y x-y| ≤ p*|x-y|) :
    -(p*momentN L U y) ≤ groupMean S L U-y ∧ groupMean S L U-y ≤ p*momentP L U y := by
  let _ := group_prob (h.left.trans h.right)
  have hh := (h.model hS.analytic).band hS.fit.measurable
  have hi : Integrable S (group L U) := hh.int continuous_id
  have hn : Integrable (fun x => max (y-x) 0) (group L U) :=
    (group_id _ _).int (f:=fun x => max (y-x) 0) (by fun_prop)
  have hw : Integrable (fun x => max (x-y) 0) (group L U) :=
    (group_id _ _).int (f:=fun x => max (x-y) 0) (by fun_prop)
  have hc : (∫ x, S x-y ∂group L U) = groupMean S L U-y := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,groupMean]
  have hr (x : ℝ) (hx : x ∈ Ioo L U) :
      -(p*max (y-x) 0) ≤ S x-y ∧ S x-y ≤ p*max (x-y) 0 := by
    rw [h.agrees hx]
    have hh' := Ioo_subset_Icc_self hx
    have hm := hb x hh'
    have hy : y ∈ Icc L U := ⟨h.left.le,h.right.le⟩
    rcases le_total x y with ha|ha
    · have he := h.strict.monotoneOn hh' hy ha
      rw [h.fixed] at he
      rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr ha)]
      rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr ha)] at hm
      exact ⟨(abs_le.mp hm).1,by linarith⟩
    have he := h.strict.monotoneOn hy hh' ha
    rw [h.fixed] at he
    rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr ha)]
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hm
    exact ⟨by linarith,(abs_le.mp hm).2⟩
  have hd : Integrable (fun x => S x-y) (group L U) := hi.sub (integrable_const _)
  have hl := integral_mono_ae (hn.const_mul p).neg hd
    ((group_interior _ _).mono fun x hx => (hr x hx).1)
  have hu := integral_mono_ae hd (hw.const_mul p)
    ((group_interior _ _).mono fun x hx => (hr x hx).2)
  simp only [Pi.neg_apply,integral_neg,integral_const_mul,hc] at hl hu
  exact ⟨hl,hu⟩

structure Retained (S g : ℝ → ℝ) (y L U z : ℝ) : Prop where
  seg : Segment S g y L U
  isolated : Isolated S g y L U
  mean : z = groupMean S L U
  spread : ∀ x ∈ Icc L U, |branch g y x-z| ≤ 0.375
  variance : actionVar S L U < 0.0107
  length : 4.25 ≤ U-L ∧ U-L ≤ 8.76

theorem Retained.ae (h : Retained S g y L U z) : ∀ᵐ x ∂group L U, |S x-z| ≤ 0.375 := by
  filter_upwards [group_interior L U] with x hx
  rw [h.seg.agrees hx]
  exact h.spread x (Ioo_subset_Icc_self hx)

theorem Segment.retain (h : Segment S g y L U) (hS : Response S g)
    (hg : Isolated S g y L U) (hw : 4.25 ≤ U-L) (hz : |groupMean S L U-y| ≤ 0.160)
    (hv : stateVar L U ≤ b) (hp : 0.041+0.033*risk g y ≤ a)
    (hmax : a ≤ 0.047) (hs : a^2*b < 0.0107) :
    Retained S g y L U (groupMean S L U) := by
  refine ⟨h,hg,rfl,?_,?_,hw,h.length⟩
  · obtain ⟨p,hp',hp'',hb⟩ := h.tight hS hg
    intro x hx
    have h₁ : |x-y| ≤ 4.40 :=
      abs_le.mpr ⟨by linarith [hx.1,h.radii.1],by linarith [hx.2,h.radii.2]⟩
    have h₂ := (hb _ hx).1.trans
      (mul_le_mul hp''.le h₁ (abs_nonneg _) (by linarith))
    linarith [abs_sub_le (branch g y x) y (groupMean S L U),abs_sub_comm y (groupMean S L U)]
  apply lt_of_le_of_lt (h.action hS hg)
  have h₁ : 0 ≤ stateVar L U := integral_nonneg fun _ => sq_nonneg _
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀
    (by linarith [risk_nonneg g y]) hp 2) hv h₁ (sq_nonneg _)) hs

theorem Segment.inner (h : Segment S g y L U) (hS : Response S g)
    (hg : Isolated S g y L U) (hy : |y| ≤ 7.50) (hp : risk g y ≤ 0.11)
    (hl : 2.38 < y-L ∧ y-L < 4.19) (hu : 2.38 < U-y ∧ U-y < 4.19) :
    Retained S g y L U (groupMean S L U) ∧ |groupMean S L U-y| < 0.114 ∧
      (0 ≤ y → groupMean S L U-y < 0.045*2.095) := by
  obtain ⟨hm,hn,hs⟩ := Bayes.interior_moments hy h.left h.right hl.2.le hu.2.le
  obtain ⟨p,hp',hp'',hb⟩ := h.tight hS hg
  have he (x : ℝ) (hx : x ∈ Icc L U) : |branch g y x-y| ≤ 0.04463*|x-y| :=
    (hb _ hx).1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  obtain ⟨h₁,h₂⟩ := h.mean_bounds hS he
  have hz : |groupMean S L U-y| < 0.114 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hv : stateVar L U ≤ 5.36 := by
    apply (Bayes.state_bound (h.left.trans h.right)).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr (h.left.trans h.right).le)
      (by linarith [hl.2,hu.2] : U-L ≤ 8.38) 2]
  exact ⟨h.retain hS hg (by linarith [hl.1,hu.1]) (by linarith) hv
    (a:=0.04463) (by linarith) (by norm_num) (by norm_num),hz,
    fun hy' => by linarith [hs hy']⟩

structure Exterior (S g : ℝ → ℝ) (y L U z : ℝ) : Prop extends Retained S g y L U z where
  range : 7.50 < y ∧ y ≤ 25.22
  shift : -0.160 < z-y ∧ z-y < 0.035
  radii : (2.08 ≤ y-L ∧ y-L ≤ 4.35) ∧ (2.20 < U-y ∧ U-y ≤ 4.40)

theorem Incoming.exterior (h : Incoming S g y L) (hS : Response S g)
    (hd : Departure g y U s t) : Exterior S g y L U (groupMean S L U) := by
  have ha := h.segment hS hd
  have hg := h.isolate hS hd
  obtain ⟨hm,hn⟩ := Bayes.exterior_moments h.range.1.le h.range.2 h.span.1 h.span.2
    ha.right hd.upper
  obtain ⟨p,hp',hp'',hb⟩ := ha.tight hS hg
  have he (x : ℝ) (hx : x ∈ Icc L U) : |branch g y x-y| ≤ 0.04661*|x-y| :=
    (hb _ hx).1.trans (mul_le_mul_of_nonneg_right (by linarith [h.acc.low]) (abs_nonneg _))
  obtain ⟨h₁,h₂⟩ := ha.mean_bounds hS he
  have hv := Bayes.exterior_state (ha.left.trans ha.right)
    (by linarith [h.range.1,h.span.2]) (by linarith [hd.upper,h.span.2])
  exact ⟨ha.retain hS hg (by linarith [hd.lower,h.span.1])
    (abs_le.mpr ⟨by linarith,by linarith⟩) hv (a:=0.047) (by linarith [h.acc.low])
    le_rfl (by norm_num),h.range,⟨by linarith,by linarith⟩,h.span,hd.lower,hd.upper⟩
#print axioms Segment.inner
#print axioms Incoming.exterior
end AppendixD
