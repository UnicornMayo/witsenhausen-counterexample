import XFluxCore

/-! E.10. Evaluating a reference triple on any positive-spacing box
with all switches in the open interval (−50,50). -/
noncomputable section
namespace WitsExt.Flux
open AppendixE AppendixE.Fit AppendixE.Fit.Compare
open Real MeasureTheory Set AppendixE.Odds AppendixE.Odds.Arc AppendixE.End.Ref
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

theorem gradient {e : Edge} {c : Cuts}
    (hd : 0 < e.d) (hc : e.Box c) (hx : ∀ i, c i ∈ Ioo (-50 : ℝ) 50) (f : Face) :
    Price.gradient (Price.objective e f) c = grad e f c := by
  obtain ⟨A,hA⟩ := construct e.z e.d 1
  obtain ⟨B,hB⟩ := construct (-e.w) e.d (-1)
  rw [actual_gradient_wide hc hx hA hB f]
  have hw (i) := Ioo_subset_Icc_self (hx i)
  have hm := sub_pos.mpr (stateLaw.strict hc.ordered.1)
  have hn := sub_pos.mpr (stateLaw.strict hc.ordered.2)
  have h₁ := flow_id hA (hw 0) (hw 1) (logRatio c)
  have h₂ := flow_id hB (hw 1) (hw 2) (-logRatio c)
  simp only [one_mul] at h₁
  simp only [neg_one_mul,reflect_interval] at h₂
  have h₃ := Heat.atomic_left hd hm hn
  have h₄ := Heat.atomic_right hd hm hn
  change _ = Price.atomic e.d (logRatio c) at h₃
  change _ = Price.atomic e.d (-logRatio c) at h₄
  funext i
  fin_cases i <;>
    simp [flux,grad,fixedFirst,gp,gq,outerG,innerG,left,right,active_eq,h₁,h₂,
      hA.value,hB.value,h₃,h₄,T_eq (hw 0),T_eq (hw 1),T_eq (hw 2),flow] <;> ring

open AppendixE.Fit.Heat
theorem evaluate_eq {e : Edge} {c : Cuts}
    (hd : 0 < e.d) (hc : e.Box c) (hx : ∀ i, c i ∈ Ioo (-50 : ℝ) 50) (f : Face) :
    evaluate e f c =
      ⟨(Price.branchPotential f e.z + Price.Vminus (-e.w) +
          Price.variableCost e c (Odds.logRatio c))/γ e.mid,
       Price.gradient (Price.objective e f) c⟩ := by
  simp only [evaluate,log_eq hc,inc_left hd,inc_right hd,combine_eq,gradient hd hc hx]

theorem exact_gradient {e : Edge} {c : Cuts}
    (hd : 0 < e.d) (hc : e.Box c) (hx : ∀ i, c i ∈ Ioo (-50 : ℝ) 50) (f : Face) :
    (evaluate e f c).g = Price.gradient (Price.objective e f) c := by
  rw [evaluate_eq hd hc hx]

open AppendixE.Price
theorem score_eq {e : Edge} {a : Cuts}
    (hd : 0 < e.d) (ha : e.Box a) (hx : ∀ i, a i ∈ Ioo (-50 : ℝ) 50) (f : Face) :
    Compare.score e f a =
      (objective e f (G ∘ a)-e.bill a (Price.gradient (objective e f) a))/e.density := by
  have h : End.quantile G ∘ (G ∘ a) = a := funext fun _ => stateLaw.inv _
  have hl : logMass (G ∘ a)=Odds.logRatio a := rfl
  rw [Compare.score,evaluate_eq hd ha hx,objective,h,hl,density_eq]
  simp only [Function.comp_apply,window_zero,debit,Compare.ratio_eq,Edge.bill,AppendixE.charge]
  ring

#print axioms gradient
#print axioms evaluate_eq
#print axioms exact_gradient
#print axioms score_eq
end WitsExt.Flux
