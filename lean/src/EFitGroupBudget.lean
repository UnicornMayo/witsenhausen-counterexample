import EFitPortal

/-! The directed allocations for the two orientations of the same law
sum to at most the actual per-unit receiver risk, including the case
of one missing neighbor. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixA AppendixD
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200

namespace Law
variable {M N : Law} {g : ℝ → ℝ}

def Opposite (M N : Law) := ∀ f : ℝ → ℝ, Measurable f →
  (∫ x, f x ∂M.μ) = ∫ x, f (-x) ∂N.μ

theorem Opposite.moment (h : M.Opposite N) : M.ν = N.ν := by
  have hh := h (fun x => x^2) (by fun_prop)
  simp_rw [neg_sq] at hh
  exact hh

theorem Opposite.avg (h : M.Opposite N) (hg : Estimator g) :
    M.avg g = N.avg (reflect g) := by
  have hc : Continuous (risk g) := continuous_iff_continuousAt.mpr fun x =>
    (hg.risk_diff x).continuousAt
  rw [Law.avg,h _ hc.measurable]
  exact integral_congr_ae (.of_forall fun x => by simpa only [neg_neg] using
    (reflect_risk g (-x)).symm)

theorem Opposite.clip (h : M.Opposite N) (y : ℝ) :
    M.clip (-y) = -N.clip y := by
  unfold Law.clip linear
  rw [h.moment,mul_neg]
  generalize N.ν/(1+N.ν)*y = x
  rcases _root_.le_total x (-0.38) with h₁|h₁
  · rw [min_eq_left (by linarith),max_eq_right (by linarith),min_eq_right (by linarith),max_eq_left h₁,neg_neg]
  rcases _root_.le_total x 0.38 with h₂|h₂
  · rw [min_eq_right (by linarith),max_eq_right (by linarith),min_eq_right h₂,max_eq_right h₁]
  rw [min_eq_right (by linarith),max_eq_left (by linarith),min_eq_left h₂,max_eq_right (by norm_num)]

theorem Opposite.sent (h : M.Opposite N) (g : ℝ → ℝ) (x : ℝ) :
    reflect (M.send true (reflect g)) x = min (g x) (N.clip x) := by
  simp only [reflect,Law.send,ite_true,neg_neg,h.clip,max_neg_neg]

theorem Opposite.average_split (h : M.Opposite N) (hg : Estimator g) :
    M.avg (M.send true (reflect g)) + N.avg (N.send true g) = N.avg g + N.avg N.clip := by
  have ha := M.send_est true (reflect_estimator hg)
  have hb := N.send_est true hg
  have hc := reflect_estimator ha
  rw [h.avg ha]
  unfold Law.avg
  rw [←integral_add (N.avg_int hc) (N.avg_int hb),←integral_add (N.avg_int hg) (N.avg_int N.clip_est)]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only [risk]
  rw [←integral_add (hc.int_risk t) (hb.int_risk t),←integral_add (hg.int_risk t) (N.clip_est.int_risk t)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [riskAt,err,h.sent,Law.send,ite_true]
  rcases _root_.le_total (g (t+x)) (N.clip (t+x)) with hh|hh
  · rw [min_eq_left hh,max_eq_right hh]
  rw [min_eq_right hh,max_eq_left hh,add_comm]

theorem Opposite.budget (h : M.Opposite N) (hg : Estimator g) (l r : Bool)
    (ha : l=true ∨ r=true) :
    M.budget l r (reflect g)+N.budget r l g ≤ N.avg g := by
  have hi : M.iso = N.iso := by rw [Law.iso,Law.iso,h.moment]
  have hid (X : Law) (f : ℝ → ℝ) : X.send false f=f := rfl
  cases l <;> cases r
  · simp at ha
  · simp only [Law.budget,hi,hid,Bool.false_eq_true,ite_false,ite_true];linarith
  · have ht := h.avg (reflect_estimator hg)
    rw [reflect_twice] at ht
    simp only [Law.budget,hi,hid,Bool.false_eq_true,ite_false,ite_true]
    linarith
  simp only [Law.budget,hi,ite_true]
  linarith only [h.average_split hg,N.clip_iso]
end Law

theorem opposites {S g : ℝ → ℝ} {y p q z : ℝ} (hs : Response S g) (hr : Retained S g y p q z) :
    (displacement hs hr (-1) (by norm_num)).Opposite (displacement hs hr 1 (by norm_num)) := by
  intro f hf
  rw [int_displacement _ _ _ _ hf,int_displacement _ _ _ _
    (show Measurable (fun x => f (-x)) by fun_prop)]
  simp only [neg_one_mul,one_mul]

#print axioms Law.Opposite.budget
#print axioms opposites
end AppendixE.Fit
