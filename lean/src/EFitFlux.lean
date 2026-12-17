import EFitHeatAtomic
import EOddsJet

/-! The three-coordinate gradient has exactly two endpoint terms per
orientation and a signed mass correction. No derivatives of independent
functions are left in this identity. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set Odds Odds.Arc End.Ref
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800

def jet (z d L x : ℝ) := jet₁ z d L (v z x)
def flow (z p q d L : ℝ) := ∫ x in p..q, jet z d L x*γ x
def gp (z p d L : ℝ) := 0.08*(p-left z)-Price.difference z d L p
def gq (z q d L : ℝ) := F z q-0.085*(q-right z)+Price.difference z d L q

def grad (e : Edge) (f : Face) (c : Cuts) : Cuts :=
  let L := logRatio c
  let t := flow e.z (c 0) (c 1) e.d L - flow (-e.w) (-(c 2)) (-(c 1)) e.d (-L)
  let c₁ := t/(G (c 1)-G (c 0))
  let c₂ := t/(G (c 2)-G (c 1))
  ![gp e.z (c 0) e.d L-c₁,
    gq e.z (c 1) e.d L-gq (-e.w) (-(c 1)) e.d (-L)+c₁+c₂-f.rate,
    -gp (-e.w) (-(c 2)) e.d (-L)-c₂]

theorem jet_cont (z d L : ℝ) : Continuous (jet z d L) := by
  have := v_cont z;unfold jet jet₁ Arc.tangent pulse;fun_prop

theorem flow_id {p q z d o : ℝ} {A : Rank.Primitive}
    (h : Represents A z d o) (hp : p ∈ Icc (-50:ℝ) 50) (hq : q ∈ Icc (-50:ℝ) 50)
    (L : ℝ) :
    A.H (G q) L-A.H (G p) L = ∫ x in p..q, jet z d L (o*x)*γ x := by
  have hd (x : ℝ) : HasDerivAt (fun t => A.H t L) (jet z d L (o*Arc.T x)) x := by
    refine (Along.left A.h x L).congr_deriv ?_
    have hv : HasDerivAt (fun y => A.S x y) (A.L x L) L := Along.right A.s x L
    simp_rw [h.value] at hv
    exact hv.unique (active_two _ _ _ _).first
  have hc : Continuous (fun x => jet z d L (o*x)) := (jet_cont _ _ _).comp
    (continuous_const.mul continuous_id')
  have ht : Continuous (fun x => jet z d L (o*Arc.T x)) := hc.comp T_cont
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (ht.intervalIntegrable (G p) (G q)),variable_integral hp hq _ hc]

theorem gradient {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (f : Face) :
    Price.gradient (Price.objective e f) c = grad e f c := by
  obtain ⟨A,hA⟩ := construct e.z e.d 1
  obtain ⟨B,hB⟩ := construct (-e.w) e.d (-1)
  rw [actual_gradient he hc hA hB f]
  have hw (i) := Ioo_subset_Icc_self (wide he hc i)
  have hd : 0 < e.d := by linarith only [he.1.within.gap.1]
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

#print axioms gradient
end AppendixE.Fit.Compare
