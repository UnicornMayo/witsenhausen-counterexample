import EFitSlot

/-! Both corrected squares share one physical predictor. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Real Set AppendixD
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000

structure Site where
  z : ℝ
  b : ℝ
  u : ℝ
  αL : ℝ
  αR : ℝ
  left : Slot
  right : Slot

namespace Site
variable (A : Site)

def L := A.left.price (-1) A.αL
def R := A.right.price 1 A.αR
def D := 1.04 + A.αL + A.αR
def k := 0.04/A.D
def data : AppendixE.Local :=
  ⟨A.z,A.k,A.b,A.u,A.left.localSide (-1) A.αL,A.right.localSide 1 A.αR⟩
def v (x : ℝ) := A.data.v x
def prior (x : ℝ) := 0.04*(x-A.z)^2 - A.D*(A.v x)^2
def quote (x : ℝ) :=
  A.left.quoted (-1) A.αL A.u (A.v x) + A.right.quoted 1 A.αR A.u (A.v x)
def corrRate := A.left.correction + A.right.correction
def corrected (y w : ℝ) :=
  A.L.ℓ*(y-w+A.L.T A.u w/(2*A.L.ℓ))^2+A.R.ℓ*(y-w+A.R.T A.u w/(2*A.R.ℓ))^2

theorem den : Fixed.D A.L A.R = A.D := by
  unfold L R Fixed.D D;rw [A.left.nominal,A.right.nominal]

theorem v_eq (x : ℝ) : A.v x = Fixed.predict A.L A.R x A.b := by
  unfold v AppendixE.Local.v data Fixed.predict
  dsimp only
  rw [A.den,k];ring

theorem paid (x y : ℝ) : A.data.paid x y = A.corrected (y-A.z) (A.v x) := by
  unfold AppendixE.Local.paid AppendixE.Side.paid
  change (A.left.localSide (-1) A.αL).ell *
      (y-A.z-A.v x + (A.left.localSide (-1) A.αL).T A.u (A.v x)/(2*(A.left.localSide (-1) A.αL).ell))^2 +
      (A.right.localSide 1 A.αR).ell *
      (y-A.z-A.v x + (A.right.localSide 1 A.αR).T A.u (A.v x)/(2*(A.right.localSide 1 A.αR).ell))^2 = _
  rw [A.left.ell,A.right.ell,A.left.T,A.right.T]
  rfl

theorem quoted (x y : ℝ) :
    A.quote x + A.data.paid x y ≤
      A.L.corr A.u (y-A.z) (A.v x) + A.R.corr A.u (y-A.z) (A.v x) + A.corrRate*(A.v x)^4 := by
  rw [A.paid]
  unfold quote corrected corrRate L R Slot.quoted Fixed.Side.corr
  linarith only [mul_le_mul_of_nonneg_right (A.left.allowance (-1) A.αL) (show 0 ≤ A.v x^4 by positivity),
    mul_le_mul_of_nonneg_right (A.right.allowance 1 A.αR) (show 0 ≤ A.v x^4 by positivity)]

def mismatch (W : ℝ) := 2*(A.L.η+A.R.η)*(W-A.u)^2

theorem joint (M : Fixed.Model ℝ) (S : ℝ → ℝ) (hy : M.Y = fun x => S x-A.z) (hw : M.w = A.v) :
    Integrable (fun x => A.data.paid x (S x)) M.μ ∧
    Integrable A.quote M.μ ∧
    (∫ x, A.quote x ∂M.μ) + (∫ x, A.data.paid x (S x) ∂M.μ) -
      A.mismatch M.W - A.corrRate * (∫ x, A.v x ^ 4 ∂M.μ) ≤
      M.lower A.L A.u + M.lower A.R A.u := by
  have hc : Integrable (fun x => A.data.paid x (S x)) M.μ := by
    simp_rw [A.paid]
    have hi := M.int A.corrected (by unfold corrected Fixed.Side.T;fun_prop)
    rw [hy,hw] at hi
    exact hi
  have hq : Integrable A.quote M.μ := by
    have hi := M.int (fun _ w => A.left.quoted (-1) A.αL A.u w + A.right.quoted 1 A.αR A.u w)
      (by unfold Slot.quoted Fixed.Side.pred Fixed.Side.T;fun_prop)
    rw [hw] at hi
    exact hi
  refine ⟨hc,hq,?_⟩
  have h₁ := M.icorr A.L A.u
  have h₂ := M.icorr A.R A.u
  have h₃ : Integrable (fun x => A.v x ^ 4) M.μ := by rw [←hw];exact M.int (fun _ w => w^4) (by fun_prop)
  have hs : Integrable (fun x => A.L.corr A.u (M.Y x) (M.w x)+A.R.corr A.u (M.Y x) (M.w x)) M.μ :=
    h₁.add h₂
  have hh := integral_mono (hq.add hc) (hs.add (h₃.const_mul A.corrRate))
    (fun x => by simp only [Pi.add_apply,hy,hw];exact A.quoted x (S x))
  simp only [Pi.add_apply] at hh
  rw [integral_add hq hc,integral_add hs (h₃.const_mul _),integral_add h₁ h₂,integral_const_mul] at hh
  unfold mismatch Fixed.Model.lower
  linarith only [hh]

#print axioms joint
end Site
end AppendixE.Fit
