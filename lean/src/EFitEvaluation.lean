import EFitIncidence

/-! Evaluation of the reference or any admissible triple. The computed
gradient contains the rate adjustment on the middle coordinate. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real Set End.Ref Heat
open AppendixD.Force (gamma_pos)
set_option maxHeartbeats 3400000
set_option maxRecDepth 8600

def M₁ (e : Edge) (c : Cuts) := window e.z (c 0) (c 1) 0
def M₂ (e : Edge) (c : Cuts) := window (-e.w) (-(c 2)) (-(c 1)) 0
def logOdds (e : Edge) (c : Cuts) := log (M₁ e c)-log (M₂ e c)+e.d*e.mid/25

structure Values where
  cost : ℝ
  g : Cuts

def combine (e : Edge) (f : Face) (c : Cuts) (a b : Charge) : Values :=
  let l := ratio e.z e.mid
  let r := ratio e.w e.mid
  let t := a.flow*l-b.flow*r
  let c₁ := t/(M₁ e c*l)
  let c₂ := t/(M₂ e c*r)
  ⟨l*a.price+r*b.price,![a.gp-c₁,a.gq-b.gq+c₁+c₂-f.rate,-b.gp-c₂]⟩

def evaluate (e : Edge) (f : Face) (c : Cuts) : Values :=
  let L := logOdds e c
  let a := incidence e.z (c 0) (c 1) (inputs e.d L 1) (Price.eta e.d) (flag f)
  let b := incidence (-e.w) (-(c 2)) (-(c 1)) (inputs e.d L (-1)) (Price.eta e.d) true
  combine e f c a b

variable {e : Edge} {c : Cuts}
theorem M₂_eq (e : Edge) (c : Cuts) :
    M₂ e c = (G (c 2)-G (c 1))/γ e.w := by
  rw [M₂,window_zero,Odds.Arc.even_gamma,Odds.Arc.reflect_G]

theorem log_eq (hc : e.Box c) : logOdds e c=Odds.logRatio c := by
  rw [logOdds,M₁,window_zero,M₂_eq,
    show e.d*e.mid/25=(e.w^2-e.z^2)/50 by unfold Edge.mid Edge.d;ring]
  exact normalized_log (sub_pos.mpr (stateLaw.strict hc.ordered.1))
    (sub_pos.mpr (stateLaw.strict hc.ordered.2)) _ _

theorem combine_eq (e : Edge) (f : Face) (c : Cuts) :
    let L := Odds.logRatio c
    combine e f c
      (single e.z (c 0) (c 1) e.d L (Price.branchPotential f e.z))
      (single (-e.w) (-(c 2)) (-(c 1)) e.d (-L) (Price.Vminus (-e.w))) =
    ⟨(Price.branchPotential f e.z + Price.Vminus (-e.w) + Price.variableCost e c L)/γ e.mid,
      grad e f c⟩ := by
  have hr (a : ℝ) : a/γ (-e.w)*ratio e.w e.mid = a/γ e.mid := by
    rw [Odds.Arc.even_gamma,cancel_density]
  have hm (a b : ℝ) : a/γ e.mid/(b/γ e.mid)=a/b := by
    rw [div_div_div_cancel_right₀ (gamma_pos e.mid).ne']
  simp only [combine,single,M₁,M₂_eq,window_zero,cancel_density,hr,
    ←sub_div,hm,grad,Price.variableCost]
  congr 1
  rw [mul_comm (ratio _ _),mul_comm (ratio _ _),cancel_density,hr]
  ring

theorem evaluate_eq (he : Physical e) (hc : e.Box c) (f : Face) :
    evaluate e f c =
      ⟨(Price.branchPotential f e.z + Price.Vminus (-e.w) +
          Price.variableCost e c (Odds.logRatio c))/γ e.mid,
       Price.gradient (Price.objective e f) c⟩ := by
  have hd : 0 < e.d := by linarith only [he.1.within.gap.1]
  simp only [evaluate,log_eq hc,inc_left hd,inc_right hd,combine_eq,gradient he hc]

theorem exact_gradient (he : Physical e) (hc : e.Box c) (f : Face) :
    (evaluate e f c).g = Price.gradient (Price.objective e f) c := by
  rw [evaluate_eq he hc]

#print axioms evaluate_eq
end AppendixE.Fit.Compare
