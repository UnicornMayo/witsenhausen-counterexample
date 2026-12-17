import EFitNormalize

/-! Exact splitting of each normalized reference account into two directed
charges, including the two endpoint mismatch deductions. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixD End.Ref
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

def cash (p q : ℝ) (f : ℝ → ℝ) := ∫ x in p..q, f x * γ x

theorem cash_add (p q : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cash p q (fun x => f x+g x) = cash p q f + cash p q g := by
  unfold cash
  simp_rw [add_mul]
  exact intervalIntegral.integral_add ((hf.mul gammaCont).intervalIntegrable _ _)
    ((hg.mul gammaCont).intervalIntegrable _ _)

theorem cash_fixed (p q c : ℝ) : cash p q (fun _ => c) = c*mass p q := by
  rw [cash,intervalIntegral.integral_const_mul,mass,G_all]

theorem cash_join (p q r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    cash p q f + cash q r f = cash p r f :=
  intervalIntegral.integral_add_adjacent_intervals ((hf.mul gammaCont).intervalIntegrable _ _)
    ((hf.mul gammaCont).intervalIntegrable _ _)

theorem cash_mirror (p q : ℝ) (f : ℝ → ℝ) :
    cash p q (fun x => f (-x)) = cash (-q) (-p) f := by
  have h := intervalIntegral.integral_comp_neg (a:=p) (b:=q) (fun x => f x*γ x)
  have he (x : ℝ) : γ (-x) = γ x := by unfold γ Force.gamma AppendixA.phi;rw [show (-x/5)^2=(x/5)^2 by ring]
  simp only [he] at h
  exact h

theorem H_eq (z : ℝ) : cash (left z) (right z) (End.Ref.F z) = End.Ref.H z := by
  rw [cash,intervalIntegral.integral_of_le (ordered z).le,End.Ref.H,End.Ref.group,
    Force.gamma_int measurableSet_Ioc]

theorem f_cont (z : ℝ) : Continuous (End.Ref.F z) := by
  unfold End.Ref.F w End.Ref.nominal v;fun_prop

theorem ref_split (z p q : ℝ) :
    cash p q (End.Ref.F z) - 0.005*(End.D γ q (right z)+End.D γ (-p) (right (-z))) =
      potential z + Price.strip z p q + potential (-z) + Price.strip (-z) (-q) (-p) := by
  have h₁ := cash_join p (left z) (right z) (f_cont z)
  have h₂ := cash_join p (right z) q (f_cont z)
  have h₃ : cash p (left z) (End.Ref.F z) = cash (right (-z)) (-p) (End.Ref.F (-z)) := by
    have hh := cash_mirror p (left z) (End.Ref.F (-z))
    have hneg (x : ℝ) : End.Ref.F (-z) (-x) = End.Ref.F z x := by
      unfold End.Ref.F;rw [neg_neg,neg_neg,neg_v,neg_stiffness];ring
    simp only [hneg,show -left z=right (-z) by unfold left right;ring] at hh
    exact hh
  rw [h₃,H_eq,site_certificate] at h₁
  simp only [Price.strip,neg_neg]
  unfold cash at *
  linarith only [h₁,h₂]

namespace Slot
def invoice (s : Slot) (z p q : ℝ) :=
  potential z + Price.strip z p q + cash p q (s.delta z)

theorem delta_cont (s : Slot) (z : ℝ) : Continuous (s.delta z) := by
  cases s with
  | absent => exact δ_cont z
  | edge P b h =>
    change Continuous (Price.difference z P.d P.L)
    unfold Price.difference Price.value AppendixE.Side.T w End.Ref.nominal v
    fun_prop
end Slot

theorem nominal_split (z p q : ℝ) (l r : Slot) :
    0.16691*mass p q + l.invoice (-z) (-q) (-p) + r.invoice z p q =
      cash p q (nominalSite z l r).prior + cash p q (nominalSite z l r).quote -
      0.005*(End.D γ q (right z)+End.D γ (-p) (right (-z))) := by
  let A := nominalSite z l r
  have hp : Continuous A.prior := by unfold Site.prior Site.v Local.v;fun_prop
  have hq : Continuous A.quote := by
    unfold Site.quote Site.v Local.v Slot.quoted Fixed.Side.pred Fixed.Side.T;fun_prop
  have hc : Continuous (fun _ : ℝ => (0.16691:ℝ)) := continuous_const
  have hf := f_cont z
  have hl : Continuous (fun x => l.delta (-z) (-x)) := (l.delta_cont (-z)).comp continuous_neg
  have hr := r.delta_cont z
  have he : (fun x => A.prior x+A.quote x) =
      (fun x => 0.16691 + End.Ref.F z x + l.delta (-z) (-x) + r.delta z x) :=
    funext (nominal_total z l r)
  have ha : Continuous (fun x => 0.16691+End.Ref.F z x) := hc.add hf
  have hb : Continuous (fun x => 0.16691+End.Ref.F z x+l.delta (-z) (-x)) := ha.add hl
  rw [←cash_add p q hp hq,he,cash_add p q hb hr,
    cash_add p q ha hl,cash_add p q hc hf,cash_fixed,cash_mirror p q (l.delta (-z))]
  unfold Slot.invoice
  linarith only [ref_split z p q]

#print axioms nominal_split
end AppendixE.Fit
