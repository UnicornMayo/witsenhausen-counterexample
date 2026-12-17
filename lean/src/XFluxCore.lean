import EFitSemantic

/-! E.10. The gradient formula requires only a first variation.
The argument follows the decomposition in EOddsArcPath and EFitFlux.
It does not use lower bounds for stiffness or physical-edge hypotheses. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank End.Ref
open AppendixD.Force (gamma_pos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable {e : Edge} {c : Cuts} {F H : Primitive}

theorem decompose_wide (hc : e.Box c) (hx : ∀ i, c i ∈ Ioo (-50 : ℝ) 50)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face) (δ : Cuts) :
    atLine (Price.objective e f) c δ =ᶠ[𝓝 0]
      fun t => Odds.along e c δ F H t + residual e f c δ t := by
  filter_upwards [row_event (hx 0) (δ 0),row_event (hx 1) (δ 1),row_event (hx 2) (δ 2),
    row_diff_pos hc.ordered.1 (δ 0) (δ 1), row_diff_pos hc.ordered.2 (δ 1) (δ 2)]
    with t hp hq hr hm hn
  let m := row (c 1) (δ 1) t-row (c 0) (δ 0) t
  let n := row (c 2) (δ 2) t-row (c 1) (δ 1) t
  have hi := variable_eq hf hh (Ioo_subset_Icc_self hp.2.2) (Ioo_subset_Icc_self hq.2.2)
    (Ioo_subset_Icc_self hr.2.2) (by rw [hp.1,hq.1];exact hm) (by rw [hr.1,hq.1];exact hn)
    (L:=log (m/n)) (by rw [hp.1,hq.1,hr.1])
  rw [hp.1,hq.1,hr.1] at hi
  have h₁ : G (c 1)-G (c 0)+(δ 1-δ 0)*t=m := by unfold m row;ring
  have h₂ : G (c 2)-G (c 1)+(δ 2-δ 1)*t=n := by unfold n row;ring
  have hl : ratio (G (c 1)-G (c 0)) (G (c 2)-G (c 1)) (δ 1-δ 0) (δ 2-δ 1) t =
      log (m/n) := by rw [ratio,line,line,h₁,h₂,log_div (ne_of_gt hm) (ne_of_gt hn)]
  change Price.branchPotential f e.z + Price.Vminus (-e.w) +
      (Price.incident e.z (End.quantile G (row (c 0) (δ 0) t)) (End.quantile G (row (c 1) (δ 1) t)) e.d (log (m/n)) +
       Price.incident (-e.w) (-(End.quantile G (row (c 2) (δ 2) t))) (-(End.quantile G (row (c 1) (δ 1) t)))
         e.d (-log (m/n))) -
      f.rate*(row (c 1) (δ 1) t-G (e.w-3.18)) = _
  rw [←hp.2.1,←hq.2.1,←hr.2.1,hi]
  simp only [Odds.along,Rank.along,hl,Overlap.cost,Overlap.w,h₁,h₂,residual,oriented,
    one_mul,neg_one_mul]
  unfold m n row line
  ring

/-- The first variation works even if the nominal stiffness has no
positive lower bound. -/
theorem inner_first (z : ℝ) {o x : ℝ} (ho : o = 1 ∨ o = -1)
    (hx : x ∈ Ioo (-50:ℝ) 50) (y : ℝ) :
    HasDerivAt (fun t => inner z (oriented o x y t)) (o*y*innerG z (o*x)) 0 := by
  have h := (row_event hx y).self_of_nhds
  have hi (a : ℝ) : HasDerivAt (inner z) (innerG z a * γ a) a := by
    refine (((FTC (F_cont z) (right z) a).sub
      ((stateLaw.diffD (right z) a).const_mul 0.085)).sub
      (FTC (w_cont z) (right z) a)).congr_deriv ?_
    unfold innerG
    ring
  refine ((hi _).comp 0 (orient_rate ho h.1 h.2.2)).congr_deriv ?_
  rw [orient_zero o hx]
  have := gamma_pos (o*x)
  field_simp

theorem residual_first (e : Edge) (f : Face) (c δ : Cuts)
    (hx : ∀ i, c i ∈ Ioo (-50 : ℝ) 50) :
    HasDerivAt (residual e f c δ) (∑ i, fixedFirst e f c i * δ i) 0 := by
  have ha := ((outSlot e.z).along (.inl rfl) (hx 0) (δ 0)).first
  have hb := inner_first e.z (.inl rfl) (hx 1) (δ 1)
  have hc := ((outSlot (-e.w)).along (.inr rfl) (hx 2) (δ 2)).first
  have hd := inner_first (-e.w) (.inr rfl) (hx 1) (δ 1)
  have ht := ((row_diff (c 1) (δ 1) 0).sub_const (G (e.w-3.18))).const_mul f.rate
  have hy := hasDerivAt_const (0:ℝ) (Price.branchPotential f e.z + Price.Vminus (-e.w))
  apply ((hy.add (((ha.add hb).add hc).add hd)).sub ht).congr_deriv
  simp [Fin.sum_univ_three,fixedFirst,outSlot]
  ring

theorem actual_gradient_wide (hc : e.Box c) (hx : ∀ i, c i ∈ Ioo (-50 : ℝ) 50)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face) :
    Price.gradient (Price.objective e f) c = fun i => flux e c F H i + fixedFirst e f c i := by
  apply coordinate
  intro δ
  obtain ⟨_,hr⟩ := first e hc δ F H
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  exact (hr.first.add (residual_first e f c δ hx)).congr_of_eventuallyEq
    (decompose_wide hc hx hf hh f δ)

end AppendixE.Odds.Arc
