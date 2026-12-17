import EFitRetained
import EComplete

/-! Identification with the explicit heat coefficients and price formulas
used in the consolidated comparison, including reflection of the cubic. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixA
set_option maxHeartbeats 3400000
set_option maxRecDepth 6500

namespace Pair
variable (P : Pair)
theorem heat (x : ℝ) : End.Heat.w P.d P.L x = phi x * P.r x := by
  have hp := P.root_pos x
  have h : End.Heat.ratio P.d P.L x = (P.root x^2)⁻¹ := by
    rw [End.Heat.ratio,P.odds_exp,←exp_nat_mul,←exp_neg,psi]
    congr 1
    norm_num;ring
  rw [End.Heat.w,h,P.r_root]
  field_simp; ring

theorem A : Price.atomic P.d P.L = P.c₀ := by
  unfold Price.atomic c₀ coeff
  congr 1
  exact integral_congr_ae (.of_forall fun x => by simp only [P.heat,P₀];ring)

theorem alpha : End.Heat.alpha P.d P.L = P.c₂ := by
  unfold End.Heat.alpha c₂ coeff
  have he (x : ℝ) : End.Heat.p₂ P.d x * End.Heat.w P.d P.L x =
      2 * (phi x * P.r x * P₂ P.d x) := by rw [P.heat];unfold End.Heat.p₂ P₂ b2;ring
  simp_rw [he,integral_const_mul];ring

theorem beta : End.Heat.beta P.d P.L = P.c₃ := by
  unfold End.Heat.beta c₃ coeff
  have he (x : ℝ) : End.Heat.p₃ P.d x * End.Heat.w P.d P.L x =
      6 * (phi x * P.r x * P₃ P.d x) := by rw [P.heat];unfold End.Heat.p₃ P₃ b2 b3;ring
  simp_rw [he,integral_const_mul];ring

end Pair
open End.Ref

namespace Slot
variable (s : Slot)
def facing (z : ℝ) : Slot → AppendixE.Side
  | .absent => Price.vacant z
  | .edge P .. => Price.side z P.d P.L

def delta (z x : ℝ) : Slot → ℝ
  | .absent => δ z x
  | .edge P .. => Price.difference z P.d P.L x

theorem forward (z : ℝ) : s.localSide 1 (alpha z) = s.facing z := by
  cases s with
  | absent => simp [localSide,active,price,facing,Price.vacant];norm_num
  | edge P b h => simp [localSide,active,price,facing,Price.side,P.alpha,P.beta,Price.eta,eta]

theorem backward (z : ℝ) : s.localSide (-1) (alpha z) = Price.neg (s.facing z) := by
  cases s with
  | absent => simp [localSide,active,price,facing,Price.vacant,Price.neg];norm_num
  | edge P b h => simp [localSide,active,price,facing,Price.side,P.alpha,P.beta,Price.eta,eta,Price.neg]

theorem adjusted (z x : ℝ) : s.quoted 1 (alpha z) (u z) (v z x) = w z x + s.delta z x := by
  cases s with
  | absent =>
    simp only [quoted,price,Fixed.Side.pred,Fixed.Side.T,Fixed.Side.χ,quartic,delta,δ,End.Ref.absent]
    ring
  | edge P b h =>
    simp only [quoted,price,Fixed.Side.pred,Fixed.Side.T,Fixed.Side.χ,quartic,delta,Price.difference,
      Price.value,Price.rate,Price.side,AppendixE.Side.T,AppendixE.Side.ell,ite_true,P.A,P.alpha,P.beta,
      Price.eta,eta]
    ring

theorem mirrored (z x : ℝ) :
    s.quoted (-1) (alpha (-z)) (u z) (v z x) = w (-z) (-x) + s.delta (-z) (-x) := by
  rw [←s.adjusted,neg_v,neg_u]
  cases s <;> simp only [quoted,price,Fixed.Side.pred,Fixed.Side.T,Fixed.Side.χ] <;> ring

end Slot

def nominalSite (z : ℝ) (l r : Slot) : Site :=
  ⟨z,b z,u z,alpha (-z),alpha z,l,r⟩

theorem nominal_den (z : ℝ) (l r : Slot) : (nominalSite z l r).D = stiffness z := by
  simp only [nominalSite,Site.D,stiffness];ring

theorem nominal_data (z : ℝ) (l r : Slot) :
    (nominalSite z l r).data = Price.localGroup z (Price.neg (l.facing (-z))) (r.facing z) := by
  unfold Site.data Site.k
  rw [nominal_den]
  simp only [nominalSite,Price.localGroup,l.backward,r.forward,k]

theorem nominal_v (z : ℝ) (l r : Slot) (x : ℝ) : (nominalSite z l r).v x = v z x := by
  rw [Site.v,nominal_data];rfl

theorem nominal_total (z : ℝ) (l r : Slot) (x : ℝ) :
    (nominalSite z l r).prior x + (nominalSite z l r).quote x =
      0.16691 + End.Ref.F z x + l.delta (-z) (-x) + r.delta z x := by
  unfold Site.prior Site.quote
  rw [nominal_v,nominal_den]
  simp only [nominalSite,l.mirrored,r.adjusted,End.Ref.F];ring

#print axioms nominal_total
#print axioms nominal_data
end AppendixE.Fit
