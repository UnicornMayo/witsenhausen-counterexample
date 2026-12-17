import EOddsAtomic
import EOddsBuild
import EOddsFixed

/-! Local decomposition of the manuscript objective in the same
mass coordinates used to state the rank correction. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank End.Ref
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
variable {F H : Primitive} {z d o L p q : ℝ}

theorem active_cont (z d L : ℝ) : Continuous (active z d L) := by
  have := v_cont z
  unfold active W;fun_prop

theorem part_eq (F : Primitive) (p q L : ℝ) :
    part F p q L = ∫ t in p..q, F.S t L := by
  have hc : Continuous (fun t => F.S t L) :=
    continuous_iff_continuousAt.mpr fun t => (Along.left F.s t L).continuousAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Along.left F.p t L)
    (hc.intervalIntegrable p q)).symm

theorem Represents.integral (h : Represents F z d o) (hp : p ∈ Icc (-50:ℝ) 50)
    (hq : q ∈ Icc (-50:ℝ) 50) (L : ℝ) :
    part F (G p) (G q) L = ∫ x in p..q, active z d L (o*x)*γ x := by
  rw [part_eq]
  simp_rw [h.value]
  exact variable_integral hp hq (fun y => active z d L (o*y))
    ((active_cont z d L).comp (continuous_const.mul continuous_id'))

theorem reflect_interval (f : ℝ → ℝ) (p q : ℝ) :
    (∫ x in p..q, f (-x)*γ x) = ∫ x in (-q)..(-p), f x*γ x := by
  have h := intervalIntegral.integral_comp_neg (a:=p) (b:=q) (fun x => f x*γ x)
  simpa only [even_gamma] using h

theorem reflect_G (p q : ℝ) : G (-p)-G (-q)=G q-G p := by
  rw [G_all,G_all]
  simpa only [one_mul] using (reflect_interval (fun _ => 1) p q).symm

theorem incident_eq (z p q d L : ℝ) : Price.incident z p q d L =
    outer z p+inner z q + (G q-G p)*Price.atomic d L +
    (∫ x in p..q, active z d L x*γ x) := by
  have hi : Continuous (fun y => w z y*γ y) := (w_cont z).mul gammaCont
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ:=volume) (right z) p) (hi.intervalIntegrable p q)
  have he (x : ℝ) : Price.difference z d L x*γ x =
      Price.atomic d L*γ x + active z d L x*γ x - w z x*γ x := by rw [active_eq];ring
  have hj : Continuous (fun y => Price.atomic d L*γ y) := continuous_const.mul gammaCont
  have hk : Continuous (fun y => active z d L y*γ y) := (active_cont z d L).mul gammaCont
  have hadd : Continuous (fun y => Price.atomic d L*γ y + active z d L y*γ y) := hj.add hk
  unfold Price.incident Price.strip outer inner
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hadd.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_add (hj.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,←G_all]
  linarith only [ht]

theorem variable_eq (ha : Represents F z d 1) {z' : ℝ} (hb : Represents H z' d (-1))
    {p q r : ℝ} (hp : p ∈ Icc (-50:ℝ) 50) (hq : q ∈ Icc (-50:ℝ) 50)
    (hr : r ∈ Icc (-50:ℝ) 50) (hm : 0 < G q-G p) (hn : 0 < G r-G q)
    (hl : L = log ((G q-G p)/(G r-G q))) :
    Price.incident z p q d L + Price.incident z' (-r) (-q) d (-L) =
      d^2*(∫ y, Overlap.B ((G q-G p)*AppendixA.phi y) ((G r-G q)*shifted d y)) +
      part F (G p) (G q) L + part H (G q) (G r) (-L) +
      (outer z p+inner z q + outer z' (-r)+inner z' (-q)) := by
  rw [incident_eq,incident_eq,reflect_G,ha.integral hp hq,hb.integral hq hr]
  simp_rw [one_mul,neg_one_mul]
  rw [reflect_interval,←atom_eq hm hn]
  rw [hl]
  ring

#print axioms variable_eq
end AppendixE.Odds.Arc
