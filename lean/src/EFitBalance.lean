import EFitInvoice

/-! Per-group comparison on the actual retained interval of initial states.
The inward neighbors are charged their exact directed gross costs. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixD End.Ref
set_option maxHeartbeats 3900000
set_option maxRecDepth 8500

def Slot.debit (s : Slot) (z p q : ℝ) :=
  mass p q*s.correction*Price.nominalPredictor.moment z p q 4

def Slot.net (s : Slot) (z p q : ℝ) := s.invoice z p q-s.debit z p q

theorem Slot.eta_max (s : Slot) (o a : ℝ) : (s.price o a).η ≤ 0.88 := by
  cases s with
  | absent => norm_num [price]
  | edge P b h =>
    have hd : P.d ≤ 8.26 := by rcases h with ⟨hh,_,_⟩|⟨_,hh,_,_⟩ <;> linarith
    change eta P.d ≤ _
    unfold eta
    nlinarith only [mul_nonneg (sub_nonneg.mpr P.lo) (sub_nonneg.mpr hd)]

variable {S g : ℝ → ℝ} {y z p q : ℝ}

theorem mismatch_bound (hp : p < q) (l r : Slot)
    (ha : End.Strip G (centeredSquare z) (G q-G p) (left z) p)
    (hb : End.Strip G (centeredSquare z) (G q-G p) (right z) q) :
    mass p q*(nominalSite z l r).mismatch ((nominalSite z l r).W p q) ≤
    0.005*(End.D γ q (right z)+End.D γ (-p) (right (-z))) := by
  let A := nominalSite z l r
  have ht := site_mismatch hp (add_nonneg A.L.pen A.R.pen)
    (show A.L.η+A.R.η ≤ 1.76 by
      unfold Site.L Site.R
      linarith only [A.left.eta_max (-1) A.αL,A.right.eta_max 1 A.αR]) ha hb
  have he : (∫ x in Ioc p q, v z x^2 ∂Bayes.source) = (G q-G p)*A.W p q := by
    change _ = mass p q * ∫ x, (nominalSite z l r).v x^2 ∂Bayes.group p q
    rw [scaled hp,Force.gamma_int measurableSet_Ioc,intervalIntegral.integral_of_le hp.le]
    simp_rw [nominal_v]
  rw [he,mul_div_cancel_left₀ _ (show G q-G p ≠ 0 from (mass_pos hp).ne')] at ht
  refine le_trans ?_ ht
  change mass p q * (2 * (A.L.η+A.R.η)*(A.W p q-u z)^2) ≤ _
  unfold mass
  exact le_of_eq (by ring)

theorem V4_eq (z p q : ℝ) (l r : Slot) :
    (nominalSite z l r).V4 p q = Price.nominalPredictor.moment z p q 4 := by
  unfold Site.V4
  simp_rw [nominal_v]
  rfl

theorem balance_of_strips (h : Price.nominalPredictor.ReferenceBounds)
    (hs : Response S g) (hr : Retained S g y p q z)
    (hz : |z| ≤ 26) (l r : Slot)
    (ha : End.Strip G (centeredSquare z) (G q-G p) (left z) p)
    (hb : End.Strip G (centeredSquare z) (G q-G p) (right z) q) :
    0.16691*mass p q +
      (∫ x in Icc p q, (Price.localGroup z (Price.neg (l.facing (-z))) (r.facing z)).paid x (S x)
        ∂Bayes.source) +
      (l.invoice (-z) (-q) (-p)-l.debit z p q) + r.net z p q ≤
    (∫ x in Icc p q, 0.04*(x-S x)^2 ∂Bayes.source)
      + mass p q*l.gross (displacement hs hr (-1) (by norm_num))
      + mass p q*r.gross (displacement hs hr 1 (by norm_num)) := by
  have hp := hr.seg.left.trans hr.seg.right
  have hh := mul_le_mul_of_nonneg_left (Site.retained (nominal_valid hz h l r) hs hr)
    (mass_pos hp).le
  rw [mul_sub,mul_sub,mul_add,mul_add,mul_add,mul_add,scaled hp,scaled hp,scaled hp,scaled hp,
    nominal_data,V4_eq] at hh
  have hs₁ := nominal_split z p q l r
  have hs₂ := mismatch_bound hp l r ha hb
  unfold cash at hs₁
  rw [restrict_eq hp,restrict_eq hp]
  unfold Slot.net Slot.debit
  simp only [Site.corrRate,nominalSite] at hh hs₁ hs₂
  linarith only [hh,hs₁,hs₂]

#print axioms balance_of_strips
end AppendixE.Fit
