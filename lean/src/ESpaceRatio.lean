import ESpaceState
import AFinishExp

/-! Lower bound on the log mass ratio. A single tangent to the
quadratic integrated hazard works throughout the outer interval. -/
noncomputable section
namespace AppendixE.Space
open Real Set AppendixA.Finish
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

def L (p q r : ℝ) := log (M p q/M q r)
def ell (d : ℝ) := 1.39+2.275*max (d-5.80) 0
def drift (q : ℝ) := 0.155*max (q-14.79) 0
def target (q v : ℝ) := v*H (q-v/2)/25

variable {p q r x v t u d : ℝ} {S g : ℝ → ℝ} {m b z w : ℝ}

theorem exp_lower {x r : ℝ} (hr : 0 < r) (hy : 0 ≤ trial (-x))
    (hs : r ≤ (trial (-x))^32) : r ≤ exp x := by
  have h := exp_upper (x:=-x) (r:=1/r) (by positivity) hy (by
    rw [div_mul_eq_mul_div,one_mul,one_le_div hr]
    exact hs)
  rw [exp_neg,←one_div,one_div_le_one_div (exp_pos _) hr] at h
  exact h

private theorem ratio (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hv : 4.25 ≤ v)
    (hd : v ≤ q-p) (ht : t ≤ q) (ht' : t ≤ 14.79)
    (hu : 1+exp u ≤ exp (target t v)) :
    u+drift q ≤ L p q r := by
  have hx : t+max (q-14.79) 0 ≤ q := by
    rw [add_comm,←le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  have he : target t v+drift q ≤ target q v := by
    unfold target H drift
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hx),
      mul_nonneg (sub_nonneg.mpr hv) (le_max_right (q-14.79) 0),
      hx,le_max_right (q-14.79) 0]
  have h₀ : 0 ≤ drift q := by unfold drift; positivity
  have h₁ : 1+exp (u+drift q) ≤ exp (target q v) := by
    apply le_trans _ (exp_le_exp.mpr he)
    rw [exp_add,exp_add]
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos (drift q)).le,
      one_le_exp_iff.mpr h₀]
  have h₂ := hazard_ratio (x:=q-v) (by linarith) (y:=q) (by linarith)
  rw [show (q-(q-v))*H ((q-v+q)/2)/25=target q v by unfold target H; ring] at h₂
  have h₃ := h₂.trans (G_anti (by linarith : p ≤ q-v))
  have hq := hp.trans hpq
  rw [L,le_log_iff_exp_le (div_pos (M_pos hpq) (M_pos hqr)),le_div_iff₀ (M_pos hqr)]
  unfold M
  linarith only [h₃,mul_le_mul_of_nonneg_right h₁ (G_pos hq).le,
    mul_pos (exp_pos (u+drift q)) (G_pos (hq.trans hqr))]

private theorem small : 1+exp 1.39 ≤ exp (target 9.70 4.25) := by
  have hx : exp 1.39 ≤ 4.02 := by apply exp_upper <;> norm_num [trial]
  have hy : 5.03 ≤ exp (target 9.70 4.25) := by
    apply exp_lower <;> norm_num [trial,target,H]
  linarith

private theorem large (ha : 5.80 ≤ d) (hb : d ≤ 6.40) :
    1+exp (ell d) ≤ exp (target (12+(d-6.40)/0.15+d-3.61) (d-1.31)) := by
  let t := (d-5.80)/0.60
  have hx : exp (-1.39) ≤ 0.25 := by apply exp_upper <;> norm_num [trial]
  have hy : exp (-2.755) ≤ 0.064 := by apply exp_upper <;> norm_num [trial]
  have hc := chord (t:=t) (by unfold t; ring_nf; linarith) (by unfold t; ring_nf; linarith) hx hy
  rw [show (1-t)*(-1.39)+t*(-2.755) = -(ell d) by
    unfold t ell; rw [max_eq_left (sub_nonneg.mpr ha)]; ring] at hc
  let a := target (12+(d-6.40)/0.15+d-3.61) (d-1.31)
  have he : exp (-(ell d)) ≤ a-ell d := by
    apply hc.trans
    unfold t a target H ell
    rw [max_eq_left (sub_nonneg.mpr ha)]
    ring_nf
    linarith only [hb,sq_nonneg (d-6.40)]
  have hj := mul_le_mul_of_nonneg_right (show exp (-(ell d))+1 ≤ exp (a-ell d) by
    linarith only [he,add_one_le_exp (a-ell d)]) (exp_pos (ell d)).le
  rw [add_mul,←exp_add,←exp_add,neg_add_cancel,exp_zero,sub_add_cancel,one_mul] at hj
  exact hj

theorem Violation.ratio_lower (c : Violation S g m b p q r z w) :
    ell (w-z)+drift q ≤ L p q r := by
  obtain ⟨hp,_,hq,_,hpq,_,hqr,_⟩ := c.cuts
  rcases le_or_gt (w-z) 5.80 with he|he
  · rw [ell,max_eq_right (sub_nonpos.mpr he),mul_zero,add_zero]
    exact ratio (by linarith) (by linarith) (by linarith) le_rfl hpq hq.le (by norm_num) small
  obtain ⟨ha,hb⟩ := c.limits he
  apply ratio (by linarith) (by linarith) (by linarith) (by linarith) ha _ _
    (large he.le c.gap.2)
  · linarith only [hb,le_max_right 10 (12+(w-z-6.40)/0.15)]
  · ring_nf; linarith only [c.gap.2]

#print axioms Violation.ratio_lower
end AppendixE.Space
