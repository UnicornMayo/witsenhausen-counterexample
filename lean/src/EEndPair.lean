import EEndAlphaLower

/-! Opposite points about the center of the overlap. For an incoming
reference edge the farther Gaussian factor shifts the paired mean
by at most s t² and depresses its total mass. -/
noncomputable section
namespace AppendixE.End.Heat.Upper
open MeasureTheory Real Filter Topology Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 2500000

def tilt (x : ℝ) := x*(exp x+exp (-x))-(exp x-exp (-x))

theorem tilt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tilt x := by
  have d (t : ℝ) : HasDerivAt tilt (t*(exp t-exp (-t))) t := by
    have h := hasDerivAt_id' t
    refine ((h.mul (h.exp.add h.neg.exp)).sub (h.exp.sub h.neg.exp)).congr_deriv ?_
    simp only [Pi.neg_apply,Pi.add_apply]
    ring
  have hm : MonotoneOn tilt (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : 0 ≤ t := mem_Ici.mp (interior_subset ht)
    rw [(d t).deriv]
    exact mul_nonneg ht' (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
  simpa [tilt] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

def rho (s t : ℝ) := exp (-t^2/2)*exp (s*t)
def total (s t : ℝ) := rho s t+rho s (-t)
def odd (s t : ℝ) := t*(rho s t-rho s (-t))

theorem paired {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    0 ≤ total s t ∧ total s t ≤ 2 ∧ 2-t^2 ≤ total s t ∧
    0 ≤ odd s t ∧ odd s t ≤ s*t^2*total s t := by
  have h : 0 ≤ s*t := mul_nonneg hs ht
  have he : total s t = exp (-t^2/2)*(exp (s*t)+exp (-(s*t))) := by
    unfold total rho
    rw [neg_sq,mul_neg,mul_add]
  have ho : odd s t = t*exp (-t^2/2)*(exp (s*t)-exp (-(s*t))) := by
    unfold odd rho
    rw [neg_sq,mul_neg,←mul_sub,mul_assoc]
  rw [he,ho]
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · have hc := cosh_le_exp_half_sq (s*t)
    rw [cosh_eq] at hc
    apply le_trans (mul_le_mul_of_nonneg_left
      (show exp (s*t)+exp (-(s*t)) ≤ 2*exp ((s*t)^2/2) by linarith only [hc]) (exp_pos _).le)
    rw [mul_left_comm,←exp_add]
    have ht' : -t^2/2+(s*t)^2/2 ≤ 0 :=
      by linarith only [pow_le_pow_left₀ h (show s*t ≤ t by simpa using mul_le_mul_of_nonneg_right hs' ht) 2]
    linarith only [exp_le_one_iff.mpr ht']
  · have hc : 2 ≤ exp (s*t)+exp (-(s*t)) :=
      by linarith only [add_one_le_exp (s*t),add_one_le_exp (-(s*t))]
    linarith only [mul_le_mul_of_nonneg_left hc (exp_pos (-t^2/2)).le,add_one_le_exp (-t^2/2)]
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
  have hh := tilt_nonneg h
  unfold tilt at hh
  linarith only [mul_nonneg (show 0 ≤ t*exp (-t^2/2) by positivity) hh]

def cond (s t : ℝ) (p : ℝ → ℝ) :=
  p t*rho s t+p (-t)*rho s (-t)

theorem compare {s t m n c d : ℝ} {p : ℝ → ℝ}
    (hs : 0 ≤ s) (hu : s ≤ 1) (ht : 0 ≤ t)
    (hh : cond s t p ≤ (m+n*t^2)*total s t)
    (hn : 0 ≤ n) (hm : m ≤ c) (hd : n ≤ d) (he : n-c/2 ≤ d) :
    cond s t p ≤ 2*c+2*d*t^2 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := paired hs hu ht
  have hp := mul_le_mul_of_nonneg_right hm h₁
  have hq := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hn (sq_nonneg t))
  rcases _root_.le_total 0 c with h|h
  · linarith only [hh,hp,hq,mul_le_mul_of_nonneg_left h₂ h,mul_le_mul_of_nonneg_right hd (sq_nonneg t)]
  linarith only [hh,hp,hq,mul_le_mul_of_nonpos_left h₃ h,mul_le_mul_of_nonneg_right he (sq_nonneg t)]

theorem expand {s t : ℝ} (p : ℝ → ℝ) :
    cond s t p = ((p t+p (-t))/2)*total s t+((p t-p (-t))/2)*(rho s t-rho s (-t)) := by
  unfold cond total;ring

#print axioms paired
#print axioms compare
end AppendixE.End.Heat.Upper
