import ESpaceState
import ESpaceU
import ESpaceObservation

/-! The initial state side of the stationarity identity.
The bound on the omitted action integral is taken after subtracting
the whole adjacent group's mean on the entire half-line. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory AppendixA AppendixD Bayes Force
set_option maxHeartbeats 2000000

variable {S g : ℝ → ℝ} {m b p q r z w a h : ℝ}

private theorem B_bound (hq : 9.70 ≤ q) (ht : q ≤ 20.80)
    (hh : h ∈ Icc 1.90 3.61) :
    h+0.07*q-2.46+5.18+50/(q+h+2.16) ≤ 10.25 := by
  have ha : 0 < q+h+2.16 := by linarith [hh.1]
  have hb : 0 < q+5.77 := by linarith
  have hi : h+50/(q+h+2.16) ≤ 3.61+50/(q+5.77) := by
    field_simp
    have hm := mul_le_mul (by linarith [hh.1] : 13 ≤ q+h+2.16)
      (by linarith : 15 ≤ q+5.77) (by norm_num) ha.le
    linarith only [hh.2,mul_nonneg (sub_nonneg.mpr hh.2)
      (show 0 ≤ (q+h+2.16)*(q+5.77)-50 by linarith)]
  have hj : 3.61+0.07*q-2.46+5.18+50/(q+5.77) ≤ 10.25 := by
    field_simp
    linarith only [hq,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ht)]
  linarith

private theorem scalar_majorant (hq : 9.70 ≤ q) (ht : q ≤ 20.80)
    (hh : h ∈ Icc 1.90 3.61) (ha : a=q+h+2.16) (hr : a ≤ r) :
    (q+h)*G q-25*gamma q+(2*(25*gamma a)+(0.86-2*(q+h))*G a) ≤
      25*U q * M q r := by
  have hp : 0 < q := by linarith
  have hl : q ≤ a := by linarith [hh.1]
  have ha' := hp.trans_le hl
  have hg := G_pos ha'
  obtain ⟨hu,hv,hw⟩ := upper_scalar hq hh
  have hga := hazard_ratio hp hl
  rw [show (a-q)*H ((q+a)/2)/25 = exponent q h by unfold exponent H; rw [ha]; ring] at hga
  have hB := B_bound hq ht hh
  rw [←ha] at hB
  have hh' := hazard hp
  unfold H at hh'
  have hj := hazard_upper ha'
  have hi := mul_le_mul_of_nonneg_right (hB.trans hw) hg.le
  have he := mul_nonneg (sub_nonneg.mpr (G_anti hr)) hu.le
  unfold M
  rw [show 50/a=2*(25/a) by ring] at hi
  linarith only [hi,he,hh',hj,mul_le_mul_of_nonneg_left hga hv,
    congrArg (fun x : ℝ => x*G a) ha]

def remainder (w x : ℝ) := 2*x+(0.86-2*w)

theorem remainder_int (w : ℝ) : Integrable (remainder w) source :=
  (state_int.const_mul _).add (integrable_const _)

theorem Violation.upper (c : Violation S g m b p q r z w) (hs : Response S g) :
    D S q ≤ M q r * U q := by
  let a := w+2.16
  obtain ⟨_,_,hq,ht,_,_,hr,ha⟩ := c.cuts
  have har : a ≤ r := by unfold a; linarith
  have hqr : q < r := by linarith
  have hI : Integrable (fun x => S x-w) source := (action_int hs).sub (integrable_const _)
  have hJ := remainder_int w
  have htail : (∫ x, S x-w ∂Force.right r) ≤ ∫ x, remainder w x ∂Force.right a := by
    have ht' : (∫ x, S x-w ∂Force.right r) ≤ ∫ x, remainder w x ∂Force.right r := by
      apply integral_mono_ae hI.restrict hJ.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      unfold remainder
      linarith only [c.test hs (har.trans hx)]
    have hn : 0 ≤ ∫ x, remainder w x ∂slab a r := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      unfold remainder
      have hx' : w+2.16 ≤ x := hx.1
      change (0:ℝ) ≤ _; linarith
    rw [←right_split har,integral_add_measure hJ.restrict hJ.restrict]
    linarith
  have hstate : (∫ x, remainder w x ∂Force.right a) =
      2*(25*gamma a)+(0.86-2*w)*G a := by
    unfold remainder
    rw [integral_add (state_int.const_mul _).restrict (integrable_const _),
      integral_const_mul,state_first,integral_const,G_mass,smul_eq_mul,mul_comm (G a)]
  rw [integral_sub (action_int hs).restrict (integrable_const _),integral_const,
    G_mass,smul_eq_mul,hstate] at htail
  have hmean : (∫ x, S x ∂Force.right q) = M q r*w+∫ x, S x ∂Force.right r := by
    rw [←right_split hqr.le,integral_add_measure (action_int hs).restrict
      (action_int hs).restrict,slab_mean c.right.toRetained]
  have hh := c.distances.2
  have hd := scalar_majorant hq.le ht.le ⟨hh.1,hh.2.le⟩ (by unfold a; ring) har
  unfold D
  rw [integral_sub (action_int hs).restrict state_int.restrict,state_first,hmean]
  unfold M at *
  linarith only [hd,htail]

#print axioms Violation.upper
end AppendixE.Space
