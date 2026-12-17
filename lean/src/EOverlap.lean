import EVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The Hessian of the atomic overlap for any two positive integrable
continuous densities. Differentiation is justified on a common open strip. -/
noncomputable section
namespace AppendixE.Rank.Overlap
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1800000

def B (a b : ℝ) := a*b/(a+b)
def B₁ (a b u v : ℝ) := (u*b^2+v*a^2)/(a+b)^2
def B₂ (a b u v : ℝ) := -2*(u*b-v*a)^2/(a+b)^3

variable {a b u v : ℝ}
theorem diff {f g : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f u t) (hg : HasDerivAt g v t)
    (hp : 0 < f t+g t) :
    HasDerivAt (fun x => B (f x) (g x)) (B₁ (f t) (g t) u v) t ∧
    HasDerivAt (fun x => B₁ (f x) (g x) u v) (B₂ (f t) (g t) u v) t := by
  constructor
  · exact ((hf.mul hg).div (hf.add hg) hp.ne').congr_deriv (by simp only [B₁,Pi.add_apply,Pi.mul_apply]; ring)
  have hw := ((hg.pow 2).const_mul u).add ((hf.pow 2).const_mul v)
  apply (hw.div ((hf.add hg).pow 2) (by simpa only [Pi.pow_apply,Pi.add_apply] using pow_ne_zero 2 hp.ne')).congr_deriv
  simp only [B₂,Pi.add_apply,Pi.pow_apply]
  field_simp
  ring

theorem bound (ha : 0 < a) (hb : 0 < b) :
    ‖B a b‖ ≤ a ∧ ‖B₁ a b u v‖ ≤ |u|+|v| ∧
      ‖B₂ a b u v‖ ≤ 2*(|u|+|v|)^2/(a+b) := by
  have h : 0 < a+b := by linarith
  have h1 := pow_le_pow_left₀ ha.le (show a ≤ a+b by linarith) 2
  have h2 := pow_le_pow_left₀ hb.le (show b ≤ a+b by linarith) 2
  have h₁ : |u*b^2+v*a^2| ≤ (|u|+|v|)*(a+b)^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (sq_nonneg a),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have h₂ : |u*b-v*a| ≤ (|u|+|v|)*(a+b) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  unfold B B₁ B₂
  simp only [Real.norm_eq_abs,abs_div,abs_of_pos h,
    abs_of_nonneg (sq_nonneg (a+b))]
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_pos (by positivity),div_le_iff₀ h]
    nlinarith
  · exact (div_le_iff₀ (by positivity)).mpr h₁
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by positivity)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs,mul_pow] at hs
  field_simp
  linarith only [hs]

def w (f : ℝ → ℝ) (m p x y : ℝ) := (m+p*x)*f y
def cost (f g : ℝ → ℝ) (m n p q t y : ℝ) := B (w f m p t y) (w g n q t y)
def grad (f g : ℝ → ℝ) (m n p q t y : ℝ) :=
  B₁ (w f m p t y) (w g n q t y) (p*f y) (q*g y)
def hess (f g : ℝ → ℝ) (m n p q t y : ℝ) :=
  B₂ (w f m p t y) (w g n q t y) (p*f y) (q*g y)
def major (f g : ℝ → ℝ) (p q y : ℝ) := |p*f y| + |q*g y|

variable {m n p q t : ℝ} {f g : ℝ → ℝ}
structure Law (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  cont : Continuous f
  int : Integrable f

theorem deriv_w (f : ℝ → ℝ) (m p x y : ℝ) :
    HasDerivAt (fun t => w f m p t y) (p*f y) x :=
  (affine m p x).first.mul_const _

theorem major_int (hf : Law f) (hg : Law g) (p q : ℝ) : Integrable (major f g p q) :=
  (hf.int.const_mul p).abs.add (hg.int.const_mul q).abs

theorem first (hf : Law f) (hg : Law g) (hm : 0 < m+p*t) (hn : 0 < n+q*t) :
    Integrable (grad f g m n p q t) ∧
    HasDerivAt (fun x => ∫ y, cost f g m n p q x y) (∫ y, grad f g m n p q t y) t := by
  have hpos (x : ℝ) (hx : 0 < m+p*x ∧ 0 < n+q*x) (y : ℝ) :
      0 < w f m p x y ∧ 0 < w g n q x y :=
    ⟨mul_pos hx.1 (hf.pos y),mul_pos hx.2 (hg.pos y)⟩
  have hcf := hf.cont.measurable
  have hcg := hg.cont.measurable
  have H (x : ℝ) : Measurable (cost f g m n p q x) := by unfold cost B w;fun_prop
  have I : Integrable (cost f g m n p q t) :=
    (hf.int.const_mul (m+p*t)).mono' (H t).aestronglyMeasurable
      (Eventually.of_forall fun y => (bound (u:=0) (v:=0)
        (hpos t ⟨hm,hn⟩ y).1 (hpos t ⟨hm,hn⟩ y).2).1)
  have hs : {x | 0 < m+p*x ∧ 0 < n+q*x} ∈ 𝓝 t :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun x => m+p*x)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun x => n+q*x))).mem_nhds ⟨hm,hn⟩
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=cost f g m n p q)
    (F':=grad f g m n p q) hs (Eventually.of_forall fun x => (H x).aestronglyMeasurable) I
    _ _ (major_int hf hg p q)
  · exact Eventually.of_forall fun y x hx =>
      (diff (deriv_w f m p x y) (deriv_w g n q x y)
        (add_pos (hpos x hx y).1 (hpos x hx y).2)).1
  · exact (show Measurable (grad f g m n p q t) by unfold grad B₁ w; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun y x hx =>
      (bound (hpos x hx y).1 (hpos x hx y).2).2.1
end AppendixE.Rank.Overlap
