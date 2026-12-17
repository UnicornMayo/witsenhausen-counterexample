import EOddsOrient
import EFitComponent

/-! The same harmonic-overlap normalization in the two orientations. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Set MeasureTheory AppendixA
set_option maxHeartbeats 2800000
set_option maxRecDepth 6400

def q (d L y : ℝ) := End.Heat.ratio d L y / (1+End.Heat.ratio d L y)^2
def kernel (d L y : ℝ) := 2*phi y * q d L y * (1/(1+End.Heat.ratio d L y))

variable {d m n : ℝ}

theorem massK_comm (d m n : ℝ) : massK d m n = massK d n m := by
  unfold massK Rank.Overlap.kappa
  congr 1
  rw [←integral_sub_left_eq_self (fun y => 2*((n*phi y)*(m*shifted d y))^2/
    (n*phi y+m*shifted d y)^3) volume d]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hh : shifted d x = phi (d-x) := by unfold shifted phi;rw [sub_sq_comm]
  have he : shifted d (d-x)=phi x := by
    unfold shifted phi
    rw [show d-x-d= -x by ring,neg_sq]
  simp only [hh,he];ring

theorem K_eq (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    massK d m n/m = d^2*(∫ y, kernel d (log (m/n)) y) := by
  rw [massK,Rank.Overlap.kappa,mul_div_assoc,←integral_div]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : End.Heat.ratio d (log (m/n)) x = (m*phi x)/(n*shifted d x) := by
    rw [End.Heat.ratio,exp_sub,exp_log (div_pos hm hn),shifted,phi,phi,
      show d*(x-d/2) = -((x-d)^2)/2- -x^2/2 by ring,exp_sub]
    field_simp
  have hp : 0 < shifted d x := phi_pos _
  have hq := phi_pos x
  rw [kernel,q,he]
  field_simp
  ring

theorem leftK {e : Edge} {c : Cuts} (hc : e.Box c) (d₀ : ℝ) :
    let a := leftSide e c d₀
    a.K = a.d^2*(∫ y, kernel a.d a.L y) :=
  K_eq (sub_pos.mpr (stateLaw.strict hc.ordered.1))
    (sub_pos.mpr (stateLaw.strict hc.ordered.2)) _

theorem rightK {e : Edge} {c : Cuts} (hc : e.Box c) (d₀ : ℝ) :
    let a := rightSide e c d₀
    a.K = a.d^2*(∫ y, kernel a.d a.L y) := by
  simp only [Local.K,Local.m,rightSide,reflect_G,actualK,logRatio,←log_inv,inv_div]
  rw [massK_comm]
  exact K_eq (sub_pos.mpr (stateLaw.strict hc.ordered.2))
    (sub_pos.mpr (stateLaw.strict hc.ordered.1)) _

theorem kernel_eq (P : Fit.Pair) (x : ℝ) :
    kernel P.d P.L x = 2*P.scale*(Fit.Mixture.K (P.psi x)^3*phi (x-P.d/2)) := by
  have hk : Fit.Mixture.K (P.psi x) = P.root x/(1+P.root x^2) := by
    rw [Fit.Mixture.K,cosh_eq,exp_neg,←P.odds_exp]
    have hp := P.root_pos x
    field_simp;ring
  have hr : End.Heat.ratio P.d P.L x = (P.root x^2)⁻¹ := by
    rw [End.Heat.ratio,P.odds_exp,←exp_nat_mul,←exp_neg,Fit.Pair.psi]
    congr 1
    norm_num;ring
  have hp := P.root_pos x
  have hw := P.kernel_eq x
  rw [P.r_root,hk] at hw
  rw [kernel,q,hr,hk]
  field_simp at hw ⊢
  rw [(eq_div_iff hp.ne').mpr hw]
  field_simp;ring

#print axioms leftK
#print axioms rightK
#print axioms kernel_eq
end AppendixE.Odds.Arc
