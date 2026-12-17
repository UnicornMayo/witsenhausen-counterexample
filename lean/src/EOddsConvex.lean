import EOddsIntegral

/-! Every affine exponential tilt of I is convex. This one fact yields
all reciprocal upper tangents and all endpoint reductions. -/
noncomputable section
namespace AppendixE.Odds
open Real Set MeasureTheory AppendixD.Force
set_option maxHeartbeats 2100000

variable {x y w a b l h t q k : ℝ}

theorem gamma_d (x : ℝ) : HasDerivAt γ (-x/25*γ x) x := by
  have hp : γ = fun u => γ 0 * exp ((0^2-u^2)/50) :=
    funext (gamma_ratio 0)
  rw [hp]
  exact (((((hasDerivAt_id' x).pow 2).const_sub (0^2)).div_const 50).exp.const_mul
    (γ 0)).congr_deriv (by norm_num; ring)

def slope (x w : ℝ) := x/25+(E x w-1)/I x w

theorem derivative (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun t => I t w) (I x w*slope x w) x := by
  have hd := ((stateLaw.derivative (x+w)).comp x ((hasDerivAt_id' x).add_const w)).sub
    (stateLaw.derivative x)
  have hp := (gamma_pos x).ne'
  refine (hd.div (gamma_d x) hp).congr_deriv ?_
  rw [slope,mul_add,mul_div_cancel₀ _ (I_pos hw x).ne',E_ratio]
  unfold I
  simp only [Pi.sub_apply,Function.comp_apply,mul_one]
  field_simp
  ring

theorem convex (hw : 0 ≤ w) (k b : ℝ) :
    ConvexOn ℝ univ (fun x => exp (k*x+b) * I x w) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  let f : ℝ → ℝ → ℝ := fun z t => exp (k*z+b-(2*z*t+t^2)/50)
  have hf (z : ℝ) : IntervalIntegrable (f z) volume 0 w :=
    (show Continuous (f z) by unfold f; fun_prop).intervalIntegrable _ _
  have he (z : ℝ) : exp (k*z+b)*I z w = ∫ t in (0:ℝ)..w, f z t := by
    rw [integral,←intervalIntegral.integral_const_mul]
    congr 1
    ext t
    unfold f E
    rw [←exp_add]
    congr 1; ring
  simp only [smul_eq_mul,he]
  have hi : IntervalIntegrable (fun t => u*f x t+v*f y t) volume 0 w :=
    ((hf x).const_mul _).add ((hf y).const_mul _)
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((hf x).const_mul _) ((hf y).const_mul _)]
  apply intervalIntegral.integral_mono_on hw (hf _) hi
  intro t _
  unfold f
  have hh := convexOn_exp.2 (mem_univ (k*x+b-(2*x*t+t^2)/50))
    (mem_univ (k*y+b-(2*y*t+t^2)/50)) hu hv huv
  simp only [smul_eq_mul] at hh
  apply le_trans _ hh
  apply exp_le_exp.mpr
  linarith only [congrArg (fun z : ℝ => z*(b-t^2/50)) huv]

theorem tangent (hw : 0 < w) (t x : ℝ) :
    I t w*exp ((x-t)*slope t w) ≤ I x w := by
  let k := -slope t w
  have hd : HasDerivAt (fun z => exp (k*z+0)*I z w) 0 t := by
    refine (((((hasDerivAt_id' t).const_mul k).add_const 0).exp).mul
      (derivative hw t)).congr_deriv ?_
    unfold k
    simp only [mul_one]
    ring
  have hm := (convex hw.le k 0).isMinOn_of_rightDeriv_eq_zero
    (show t ∈ interior (univ : Set ℝ) by simp)
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t))
  have hi := hm (mem_univ x)
  change exp (k*t+0)*I t w ≤ exp (k*x+0)*I x w at hi
  rw [show (x-t)*slope t w=(k*t+0)-(k*x+0) by unfold k; ring,
    exp_sub,←mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm (I t w),mul_comm (I x w)]
  exact hi

theorem reciprocal (hw : 0 < w) (t x : ℝ) :
    1 / I x w ≤ exp ((t-x)*slope t w)/I t w := by
  have hs := mul_le_mul_of_nonneg_right (tangent hw t x) (exp_pos ((t-x)*slope t w)).le
  rw [mul_assoc,←exp_add,show (x-t)*slope t w+(t-x)*slope t w=0 by ring,
    exp_zero,mul_one] at hs
  rw [div_le_div_iff₀ (I_pos hw _) (I_pos hw _),one_mul,mul_comm (exp _)]
  exact hs

theorem endpoints {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f) (hab : a < b)
    (hq : q ∈ Icc a b) (ha : f a ≤ h) (hb : f b ≤ h) : f q ≤ h := by
  let t := (q-a)/(b-a)
  have hp := sub_pos.mpr hab
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq.1) hp.le
  have hu : t ≤ 1 := (div_le_one hp).mpr (by linarith [hq.2])
  have hi := hc.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr hu) ht (by ring)
  simp only [smul_eq_mul] at hi
  rw [show (1-t)*a+t*b=q by unfold t; field_simp; ring] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb ht]

#print axioms tangent
end AppendixE.Odds
