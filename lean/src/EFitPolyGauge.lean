import EFitTaylor

/-! Two integrated polynomial estimates. Both use the same moments. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real MeasureTheory Set
set_option maxHeartbeats 2700000
set_option maxRecDepth 7200

def row {K : Type} [Field K] (j : ℕ) (x a b c d e f : K) :=
  a*moment 14 j x + b*moment 14 (j+1) x + c*moment 14 (j+2) x +
  d*moment 14 (j+3) x + e*moment 14 (j+4) x + f*moment 14 (j+5) x

theorem row_eval (j : ℕ) (x a b c d e f : ℝ) :
    unit (fun t => t^j*((a+b*t+c*t^2+d*t^3+e*t^4+f*t^5)*pol 14 (x*t))) =
      row j x a b c d e f := by
  let v := fun i : ℕ => fun t : ℝ => t^i * pol 14 (x*t)
  have hv (k : ℝ) (i : ℕ) : IntervalIntegrable (fun t : ℝ => k*v i t) volume 0 1 :=
    ((show Continuous (v i) by unfold v; exact (continuous_id'.pow _).mul ((pol_cont _).comp
      (continuous_const.mul continuous_id'))).intervalIntegrable _ _).const_mul _
  have he (t : ℝ) : t^j*((a+b*t+c*t^2+d*t^3+e*t^4+f*t^5)*pol 14 (x*t)) =
      a*v j t+b*v (j+1) t+c*v (j+2) t+d*v (j+3) t+e*v (j+4) t+f*v (j+5) t := by
    simp only [v,pow_add];ring
  have h₁ := (hv a j).add (hv b (j+1))
  have h₂ := h₁.add (hv c (j+2))
  have h₃ := h₂.add (hv d (j+3))
  have h₄ := h₃.add (hv e (j+4))
  unfold row unit
  simp_rw [he]
  rw [intervalIntegral.integral_add h₄ (hv f _),intervalIntegral.integral_add h₃ (hv e _),
      intervalIntegral.integral_add h₂ (hv d _),intervalIntegral.integral_add h₁ (hv c _),
      intervalIntegral.integral_add (hv a _) (hv b _)]
  have hu (i : ℕ) : (∫ t in (0:ℝ)..1, v i t) = moment 14 i x := unit_moment _ _ _
  simp_rw [intervalIntegral.integral_const_mul,hu]

def F (x b t : ℝ) := (1+b*(t-t^2)+(b*(t-t^2))^2/2)*pol 14 (x*t)
def low {K : Type} [Field K] (j : ℕ) (x b : K) :=
  row j x 1 b (b^2/2-b) (-(b^2)) (b^2/2) 0

theorem F_eval (j : ℕ) (x b : ℝ) : unit (fun t => t^j*F x b t)=low j x b := by
  unfold low;rw [←row_eval]
  congr 1;ext t;unfold F;ring

theorem F_bound {x b t : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    F x b t ∈ Icc 0 (exp (x*t+b*(t-t^2))) := by
  have h := mul_nonneg hb (show 0 ≤ t-t^2 by nlinarith only [ht.1,ht.2])
  have hv := pol_pos (mul_nonneg hx ht.1) 14
  unfold F
  refine ⟨by positivity,?_⟩
  rw [exp_add,mul_comm (exp _)]
  apply mul_le_mul _ (sum_le_exp_of_nonneg (mul_nonneg hx ht.1) _) hv (exp_pos _).le
  have hh := sum_le_exp_of_nonneg h 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith only [hh]

def V (u v : ℝ) := unit (fun t => (1-t)*exp (-(u*t)-v*t^2))
def high {K : Type} [Field K] (u v : K) :=
  row 0 (-u) 1 (-1) (-v) v (v^2/2) (-(v^2/2))

theorem V_pos (u v : ℝ) : 0 < V u v := by
  apply intervalIntegral.integral_pos zero_lt_one (by fun_prop)
  · intro t ht;exact mul_nonneg (sub_nonneg.mpr ht.2) (exp_pos _).le
  exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp⟩

theorem V_eval {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : V u v ≤ high u v := by
  rw [high,←row_eval]
  have hp : Continuous (fun t => pol 14 (-u*t)) := (pol_cont _).comp (by fun_prop)
  refine u_mono (by fun_prop) (by fun_prop) ?_
  intro t ht
  have hc := even 7 (mul_nonneg hu ht.1)
  have hd := even 1 (mul_nonneg hv (sq_nonneg t))
  norm_num [pol,Finset.sum_range_succ,Nat.factorial] at hd
  rw [sub_eq_add_neg (-(u*t)),exp_add]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hc hd (exp_pos _).le ((exp_pos _).le.trans hc))
    (sub_nonneg.mpr ht.2)).trans_eq ?_
  rw [neg_mul];norm_num;ring

#print axioms F_eval
#print axioms V_eval
end AppendixE.Fit.Gauge
