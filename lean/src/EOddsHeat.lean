import EOddsTensor
import EEndHeatValid
import ERank

/-! Two actual log-ratio derivatives of the heat coefficients. Both
differentiations are dominated by an absolute Gaussian moment. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Filter Topology Rank AppendixA End.Heat
set_option maxHeartbeats 2300000

def frac (d L x : ℝ) := End.Heat.ratio d L x / (1+End.Heat.ratio d L x)
def w₁ (d L x : ℝ) := -frac d L x*w d L x
def w₂ (d L x : ℝ) := frac d L x*(2*frac d L x-1)*w d L x

theorem Dlog (d L x : ℝ) :
    HasDerivAt (fun t => w d t x) (w₁ d L x) L ∧
    HasDerivAt (fun t => w₁ d t x) (w₂ d L x) L := by
  have ht : HasDerivAt (fun t => End.Heat.ratio d t x) (End.Heat.ratio d L x) L := by
    exact (((hasDerivAt_id' L).sub_const (d*(x-d/2))).exp).congr_deriv (by simp [End.Heat.ratio])
  have hp : 0 < End.Heat.ratio d L x := exp_pos _
  have hr : HasDerivAt (fun t => frac d t x) (frac d L x*(1-frac d L x)) L := by
    refine (ht.div (ht.const_add 1) (by positivity)).congr_deriv ?_
    unfold frac;field_simp
  have hf : HasDerivAt (fun t => w d t x) (w₁ d L x) L := by
    refine ((hasDerivAt_const L (phi x)).div (ht.const_add 1) (by positivity)).congr_deriv ?_
    unfold w₁ frac w;field_simp;ring
  exact ⟨hf,(hr.neg.mul hf).congr_deriv (by simp only [w₁,w₂,Pi.neg_apply];ring)⟩

theorem Wabs (d L x : ℝ) :
    |w d L x| ≤ phi x ∧ |w₁ d L x| ≤ phi x ∧ |w₂ d L x| ≤ phi x := by
  have hp : 0 < End.Heat.ratio d L x := exp_pos _
  have hr : |frac d L x| ≤ 1 := by
    unfold frac
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith
  have ht : |2*frac d L x-1| ≤ 1 := by
    have : 0 ≤ frac d L x := by unfold frac;positivity
    exact abs_le.mpr ⟨by linarith,by linarith only [(abs_le.mp hr).2]⟩
  have hf : |w d L x| ≤ phi x := by
    rw [abs_of_pos (wpos _ _ _),w]
    exact div_le_self (phi_pos _).le (by linarith)
  rw [w₁,w₂,abs_mul,abs_neg,abs_mul,abs_mul]
  exact ⟨hf,(mul_le_of_le_one_left (abs_nonneg _) hr).trans hf,
    (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ hr (abs_nonneg _) ht)).trans hf⟩

theorem Dint {f g : ℝ → ℝ → ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hi : Integrable (fun x => p x*phi x) volume)
    (cf : ∀ L, Continuous (f L)) (cg : ∀ L, Continuous (g L))
    (hf : ∀ L x, |f L x| ≤ phi x) (hg : ∀ L x, |g L x| ≤ phi x)
    (hd : ∀ L x, HasDerivAt (fun t => f t x) (g L x) L) (L : ℝ) :
    HasDerivAt (fun t => ∫ x, p x*f t x) (∫ x, p x*g L x) L := by
  have h₁ : Integrable (fun x => p x*f L x) volume := by
    refine hi.mono (hp.mul (cf L)).aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos x)]
    exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x => p x*f t x) (F':=fun t x => p x*g t x)
    (s:=Set.univ) (by simp) (.of_forall fun t => (hp.mul (cf t)).aestronglyMeasurable) h₁
    (hp.mul (cg L)).aestronglyMeasurable ?_ hi.abs ?_).2
  · refine .of_forall fun x t _ => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (phi_pos x)]
    exact mul_le_mul_of_nonneg_left (hg _ _) (abs_nonneg _)
  exact .of_forall fun x t _ => (hd t x).const_mul _

theorem log_two {p : ℝ → ℝ} (hp : Continuous p)
    (hi : Integrable (fun x => p x*phi x) volume) (d L : ℝ) :
    Two (fun t => ∫ x, p x*w d t x) L (∫ x, p x*w₁ d L x) (∫ x, p x*w₂ d L x) := by
  have hc (t : ℝ) : Continuous (frac d t) := by
    unfold frac End.Heat.ratio; fun_prop (disch := intro; positivity)
  have hc₁ (t : ℝ) : Continuous (w₁ d t) := (hc t).neg.mul (w_cont d t)
  have hc₂ (t : ℝ) : Continuous (w₂ d t) :=
    ((hc t).mul ((continuous_const.mul (hc t)).sub continuous_const)).mul (w_cont d t)
  exact ⟨fun t => ∫ x, p x*w₁ d t x,
    .of_forall (Dint hp hi (w_cont d) hc₁ (fun t x => (Wabs d t x).1)
      (fun t x => (Wabs d t x).2.1) (fun t x => (Dlog d t x).1)),rfl,
    Dint hp hi hc₁ hc₂ (fun t x => (Wabs d t x).2.1)
      (fun t x => (Wabs d t x).2.2) (fun t x => (Dlog d t x).2) L⟩

theorem alpha_two (d L : ℝ) :
    Two (alpha d) L (d/2*∫ x, p₂ d x*w₁ d L x) (d/2*∫ x, p₂ d x*w₂ d L x) := by
  refine Two.scale _ (log_two (by unfold p₂;fun_prop) ?_ d L)
  convert (Free.centered (-d) (-1) d (-1) 0).1 using 1
  funext x
  unfold p₂ Free.quartic;ring

theorem beta_two (d L : ℝ) :
    Two (beta d) L (d/6*∫ x, p₃ d x*w₁ d L x) (d/6*∫ x, p₃ d x*w₂ d L x) := by
  refine Two.scale _ (log_two (by unfold p₃;fun_prop) ?_ d L)
  convert (Free.centered 3 (-3*d) 0 d (-1)).1 using 1
  funext x
  unfold p₃ Free.quartic;ring

theorem alpha_smooth (d : ℝ) : Smooth (alpha d) := fun L => ⟨_,_,alpha_two d L⟩
theorem beta_smooth (d : ℝ) : Smooth (beta d) := fun L => ⟨_,_,beta_two d L⟩

#print axioms alpha_two
#print axioms beta_two
end AppendixE.Odds.Arc
