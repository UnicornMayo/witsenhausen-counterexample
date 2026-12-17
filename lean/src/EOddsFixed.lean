import EOddsRegular

/-! The log-ratio independent part is a sum of four univariate terms
and an affine transfer. It is twice differentiable on the full cut box. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank End.Ref
open AppendixD.Force (gamma gamma_pos)
set_option maxHeartbeats 2400000

theorem even_gamma (x : ℝ) : γ (-x)=γ x := by
  unfold γ gamma AppendixA.phi
  rw [show -x/5 = -(x/5) by ring,neg_sq]

def nomSlope (B U v : ℝ) :=
  let a := -1.64*U
  (2*a*v+3*B*(v^2-U))*(1-4*a-12*B*v)

theorem nomDeriv (A B U v : ℝ) :
    HasDerivAt (nominal A B U) (nomSlope B U v) v := by
  have ht := hasDerivAt_id' v
  have hw := (ht.pow 2).sub_const U
  have hu := ((ht.pow 3).sub (ht.const_mul (3*U))).const_mul B
  have hh := ((hw.const_mul (3*B)).sub (ht.const_mul (3.28*U))).pow 2
  refine ((((hasDerivAt_const v (A+0.82*U^2)).sub
    ((ht.pow 2).const_mul (1.64*U))).add hu).sub hh).congr_deriv ?_
  simp only [nomSlope,Pi.sub_apply,Pi.pow_apply]
  ring

theorem v_deriv (z x : ℝ) : HasDerivAt (v z) (k z) x :=
  (((hasDerivAt_id' x).sub_const (b z)).const_mul (k z)).congr_deriv (by ring)

theorem w_deriv (z x : ℝ) : HasDerivAt (w z) (nomSlope (beta z) (u z) (v z x)*k z) x :=
  (nomDeriv _ _ _ _).comp x (v_deriv z x)

theorem w_cont (z : ℝ) : Continuous (w z) :=
  continuous_iff_continuousAt.mpr fun x => (w_deriv z x).continuousAt
theorem F_cont (z : ℝ) : Continuous (F z) := by
  have h := w_cont
  have hx := v_cont z
  unfold F
  fun_prop

def outer (z x : ℝ) :=
  0.08*End.D γ (-x) (right (-z))+(∫ y in right z..x, w z y*γ y)
def inner (z x : ℝ) :=
  (∫ y in right z..x, F z y*γ y) - 0.085*End.D γ x (right z) -
    (∫ y in right z..x, w z y*γ y)
def outerG (z x : ℝ) := 0.08*(x+right (-z))+w z x
def innerG (z x : ℝ) := F z x - 0.085*(x-right z)-w z x
def outerC (z x : ℝ) := 0.08+k z*nomSlope (beta z) (u z) (v z x)
def innerC (z x : ℝ) :=
  0.08*(x-z)-0.08*v z x+k z*nomSlope (-beta (-z)) (u z) (v z x)-0.085

theorem FTC {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun t => ∫ y in a..t, f y*γ y) (f x*γ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((hf.mul gammaCont).intervalIntegrable _ _)
    (hf.mul gammaCont).stronglyMeasurable.stronglyMeasurableAtFilter (hf.mul gammaCont).continuousAt

structure Slot where
  cost : ℝ → ℝ
  grad : ℝ → ℝ
  curv : ℝ → ℝ
  d₁ : ∀ x, HasDerivAt cost (grad x*γ x) x
  d₂ : ∀ x, HasDerivAt grad (curv x) x

def outSlot (z : ℝ) : Slot where
  cost := outer z
  grad := outerG z
  curv := outerC z
  d₁ x := by
    have hm := (stateLaw.diffD (right (-z)) (-x)).comp x (hasDerivAt_id' x).neg
    refine ((hm.const_mul 0.08).add (FTC (w_cont z) (right z) x)).congr_deriv ?_
    rw [even_gamma,outerG];ring
  d₂ x := by
    refine ((((hasDerivAt_id' x).add_const (right (-z))).const_mul 0.08).add (w_deriv z x)).congr_deriv ?_
    unfold outerC;ring

def inSlot (z : ℝ) (hz : 0 < stiffness z) : Slot where
  cost := inner z
  grad := innerG z
  curv := innerC z
  d₁ x := by
    refine (((FTC (F_cont z) (right z) x).sub
      ((stateLaw.diffD (right z) x).const_mul 0.085)).sub (FTC (w_cont z) (right z) x)).congr_deriv ?_
    unfold innerG;ring
  d₂ x := by
    have he : innerG z = fun t => 0.04*(t-z)^2 - stiffness z*(v z t)^2 +
        nominal (A (-z)) (-beta (-z)) (u z) (v z t) - 0.16691 - 0.085*(t-right z) := by
      ext t;rw [innerG,F,neg_w];ring
    rw [he]
    have hx := (hasDerivAt_id' x).sub_const z
    have hu := ((v_deriv z x).pow 2).const_mul (stiffness z)
    have hf := (nomDeriv (A (-z)) (-beta (-z)) (u z) _).comp x (v_deriv z x)
    refine (((((((hx.pow 2).const_mul 0.04).sub hu).add hf).sub_const 0.16691).sub
      (((hasDerivAt_id' x).sub_const (right z)).const_mul 0.085))).congr_deriv ?_
    have h : stiffness z*k z=0.04 := by rw [k,mul_div_cancel₀ _ hz.ne']
    simp only [innerC]
    linarith only [congrArg (fun r => r*v z x) h]

#print axioms outSlot
#print axioms inSlot
end AppendixE.Odds.Arc
