import EOddsSplit
import EOddsSlot

/-! The exact local representation of Price.objective on every
mass-coordinate line through any physical or reference cut. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

variable {e : Edge} {c : Cuts} {F H : Primitive}

theorem row_diff_pos {p q : ℝ} (hp : p < q) (x y : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < row q y t-row p x t := by
  have ht : ContinuousAt (fun t => row q y t-row p x t) 0 :=
    (show Continuous (fun t => row q y t-row p x t) by unfold row;fun_prop).continuousAt
  exact ht.eventually (lt_mem_nhds (show 0 < row q y 0-row p x 0 by
    simpa [row] using stateLaw.strict hp))

theorem decompose (he : Physical e) (hc : e.Box c)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face) (δ : Cuts) :
    atLine (Price.objective e f) c δ =ᶠ[𝓝 0]
      fun t => Odds.along e c δ F H t + residual e f c δ t := by
  have hx := wide he hc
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

#print axioms decompose
end AppendixE.Odds.Arc
