import EFitEdge

/-! A directed receiver comparison. In an interior group split the estimate
at a clipped linear estimate. The maximum goes to the neighbor on the
right, the minimum to the neighbor on the left. No neighboring posterior
regularity or measurable selection arguments are needed. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixA AppendixD
set_option maxHeartbeats 2800000
set_option maxRecDepth 6200

def shift (g : ℝ → ℝ) (z x : ℝ) := g (z+x)-z

theorem shift_est {g : ℝ → ℝ} (hg : Estimator g) (z : ℝ) : Estimator (shift g z) := by
  obtain ⟨h,c,hc,he⟩ := hg
  refine ⟨by unfold shift;fun_prop,c*(1+|z|)+|z|,by positivity,fun x => ?_⟩
  unfold shift
  linarith only [abs_sub (g (z+x)) z,he (z+x),mul_le_mul_of_nonneg_left (abs_add_le z x) hc,
    mul_nonneg (abs_nonneg z) (abs_nonneg x),show 0 ≤ c*|z| * |x| by positivity]

theorem shift_risk (g : ℝ → ℝ) (z x : ℝ) : risk (shift g z) (x-z) = risk g x := by
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  unfold riskAt err shift
  rw [show z+(x-z+y)=x+y by ring];ring

theorem shift_neg (g : ℝ → ℝ) (z : ℝ) : shift (reflect g) (-z) = reflect (shift g z) := by
  funext x
  unfold shift reflect
  rw [show -(-z+x)=z+ -x by ring];ring

namespace Law
variable (M : Law) {g : ℝ → ℝ}

def avg (g : ℝ → ℝ) := ∫ t, risk g t ∂M.μ
def observe (g : ℝ → ℝ) (y : ℝ) := ∫ t, (t-g y)^2*phi (y-t) ∂M.μ

theorem avg_int (hg : Estimator g) : Integrable (risk g) M.μ :=
  M.int (continuous_iff_continuousAt.mpr fun x => (hg.risk_diff x).continuousAt)

theorem observe_avg (hg : Estimator g) :
    Integrable (M.observe g) volume ∧ (∫ y, M.observe g y) = M.avg g := by
  let f (p : ℝ × ℝ) := (p.1-g p.2)^2*phi (p.2-p.1)
  have he (t : ℝ) : (fun y => f (t,y)) = fun y => riskAt g t (y-t) := by
    funext y
    simp only [f,riskAt,err,add_sub_cancel];ring
  have hi : Integrable f (M.μ.prod volume) := by
    have hm := hg.measurable
    have hf : Measurable f := by unfold f phi;fun_prop
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨.of_forall fun t => by rw [he t];exact (hg.int_risk t).comp_sub_right t,?_⟩
    have hn (t y : ℝ) : 0 ≤ f (t,y) := mul_nonneg (sq_nonneg _) (phi_pos _).le
    simp_rw [Real.norm_of_nonneg (hn _ _),he,integral_sub_right_eq_self]
    exact M.avg_int hg
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ y, ∫ t, f (t,y) ∂M.μ) = _
  rw [←integral_integral_swap (f:=fun t y => f (t,y)) hi]
  simp_rw [he,integral_sub_right_eq_self]
  rfl

def clip (x : ℝ) := max (-0.38) (min 0.38 (M.linear x))
def send (other : Bool) (g : ℝ → ℝ) (x : ℝ) := if other then max (g x) (M.clip x) else g x
def budget (active other : Bool) (g : ℝ → ℝ) :=
  if active then M.avg (M.send other g)-M.iso/2 else M.iso/2

theorem clip_bound (x : ℝ) : |M.clip x| ≤ 0.38 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_est : Estimator M.clip := by
  refine ⟨by unfold clip linear;fun_prop,1,by norm_num,fun x => ?_⟩
  linarith only [M.clip_bound x,abs_nonneg x]

theorem send_est (other : Bool) (hg : Estimator g) : Estimator (M.send other g) := by
  cases other with
  | false => exact hg
  | true =>
    obtain ⟨h,c,hc,hb⟩ := hg
    refine ⟨by unfold send clip linear;simp only [ite_true];fun_prop,c+1,by positivity,fun x => ?_⟩
    simp only [send,ite_true]
    rcases _root_.le_total (g x) (M.clip x) with hx|hx
    · rw [max_eq_right hx]
      linarith only [M.clip_bound x,abs_nonneg x,hc,mul_nonneg hc (abs_nonneg x)]
    rw [max_eq_left hx]
    linarith only [hb x,abs_nonneg x]

theorem clip_iso : M.avg M.clip ≤ M.iso := by
  rw [←M.isolated.2]
  apply integral_mono_ae (M.avg_int M.clip_est) M.isolated.1
  filter_upwards [M.support] with t ht
  apply integral_mono (M.clip_est.int_risk t) (M.loss_linear t).1
  intro y
  unfold riskAt err clip
  apply mul_le_mul_of_nonneg_right _ (phi_pos y).le
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  rcases _root_.le_total (M.linear (t+y)) (-0.38) with hx|hx
  · rw [min_eq_right (by linarith),max_eq_left hx]
    exact sq_le_sq' (by linarith) (by linarith) |>.trans_eq (neg_sq _)
  rcases _root_.le_total (M.linear (t+y)) 0.38 with hu|hu
  · rw [min_eq_right hu,max_eq_right hx]
  rw [min_eq_left hu,max_eq_right (by norm_num)]
  exact sq_le_sq' (by linarith) (by linarith)

theorem send_floor (other : Bool) (g : ℝ → ℝ) (x : ℝ) :
    g x ≤ M.send other g x ∧ (M.send other g x = g x ∨ M.send other g x ≤ 0.38) := by
  cases other with
  | false => exact ⟨le_rfl,.inl rfl⟩
  | true =>
    refine ⟨le_max_left _ _,?_⟩
    simp only [send,ite_true]
    rcases _root_.le_total (g x) (M.clip x) with hx|hx
    · rw [max_eq_right hx];exact .inr (abs_le.mp (M.clip_bound _)).2
    exact .inl (max_eq_left hx)
end Law

#print axioms Law.observe_avg
#print axioms Law.clip_iso
end AppendixE.Fit
