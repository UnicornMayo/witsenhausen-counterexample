import EVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A constructor for mass-coordinate primitives of finite sums of
products h(L)g(x), with h twice differentiable and g differentiable.
All identities for the two log-odds derivatives are retained. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank
set_option maxHeartbeats 2200000

def Complete (F : Primitive) := ∀ x L, ∃ u, HasDerivAt (F.L x) u L ∧
  HasDerivAt (fun t => F.Z t L) u x
def Can (s : ℝ → ℝ → ℝ) := ∃ F : Primitive, Complete F ∧ (∀ x L, F.S x L = s x L)
def Smooth (h : ℝ → ℝ) := ∀ L, ∃ j k, Two h L j k

theorem smooth_const (x : ℝ) : Smooth (fun _ => x) :=
  fun _ => ⟨0,0,fun _ => 0,Eventually.of_forall (fun _ => hasDerivAt_const _ _),rfl,
    hasDerivAt_const _ _⟩

variable {a b : ℝ → ℝ} {s g : ℝ → ℝ → ℝ} {F : Primitive}

theorem Smooth.add (ha : Smooth a) (hb : Smooth b) : Smooth (fun l => a l+b l) := by
  intro L
  obtain ⟨_,_,h⟩ := ha L
  obtain ⟨_,_,k⟩ := hb L
  exact ⟨_,_,h.add k⟩

theorem Smooth.mul (ha : Smooth a) (hb : Smooth b) : Smooth (fun l => a l*b l) := by
  intro L
  obtain ⟨_,_,h⟩ := ha L
  obtain ⟨_,_,k⟩ := hb L
  exact ⟨_,_,h.mul k⟩

theorem Smooth.d₁ (ha : Smooth a) (x : ℝ) : HasDerivAt a (deriv a x) x := by
  obtain ⟨_,_,h⟩ := ha x
  rw [h.first.deriv]
  exact h.first

theorem Smooth.d₂ (ha : Smooth a) (x : ℝ) : HasDerivAt (deriv a) (deriv (deriv a) x) x := by
  obtain ⟨_,_,h⟩ := ha x
  rw [h.second.deriv]
  exact h.second

theorem Along.left {f x l : ℝ → ℝ → ℝ} (h : Along f x l) (t L : ℝ) :
    HasDerivAt (fun y => f y L) (x t L) t := by
  simpa using h (hasDerivAt_id' t) (hasDerivAt_const t L)

theorem Along.right {f x l : ℝ → ℝ → ℝ} (h : Along f x l) (t L : ℝ) :
    HasDerivAt (f t) (l t L) L := by
  simpa using h (hasDerivAt_const L t) (hasDerivAt_id' L)

theorem Can.fixed (ha : Differentiable ℝ a) : Can (fun x _ => a x) := by
  let P := fun x => ∫ t in (0:ℝ)..x, a t
  have hd (x : ℝ) : HasDerivAt P (a x) x :=
    intervalIntegral.integral_hasDerivAt_right (ha.continuous.intervalIntegrable _ _)
      ha.continuous.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuous.continuousAt
  refine ⟨⟨fun x _ => P x,fun x _ => a x,fun _ _ => 0,
    fun x _ => deriv a x,fun _ _ => 0,fun _ _ => 0,?_,?_,?_⟩,?_,fun _ _ => rfl⟩
  · intro u v t p h hu _
    exact ((hd _).comp t hu).congr_deriv (by ring)
  · intro u v t p h hu _
    exact ((ha _).hasDerivAt.comp t hu).congr_deriv (by ring)
  · intro u v t p h _ _
    exact (hasDerivAt_const _ _).congr_deriv (by ring)
  exact fun _ _ => ⟨0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem Can.add (hs : Can s) (hg : Can g) : Can (fun x l => s x l+g x l) := by
  obtain ⟨A,hA,hA'⟩ := hs
  obtain ⟨B,hB,hB'⟩ := hg
  refine ⟨⟨fun x l => A.P x l+B.P x l,fun x l => A.S x l+B.S x l,
    fun x l => A.H x l+B.H x l,fun x l => A.X x l+B.X x l,
    fun x l => A.L x l+B.L x l,fun x l => A.Z x l+B.Z x l,?_,?_,?_⟩,?_,?_⟩
  · intro _ _ _ _ _ hu hv
    exact ((A.p hu hv).add (B.p hu hv)).congr_deriv (by ring)
  · intro _ _ _ _ _ hu hv
    exact ((A.s hu hv).add (B.s hu hv)).congr_deriv (by ring)
  · intro _ _ _ _ _ hu hv
    exact ((A.h hu hv).add (B.h hu hv)).congr_deriv (by ring)
  · intro x l
    obtain ⟨_,ha,ha'⟩ := hA x l
    obtain ⟨_,hb,hb'⟩ := hB x l
    exact ⟨_,ha.add hb,ha'.add hb'⟩
  exact fun x l => congrArg₂ (·+·) (hA' x l) (hB' x l)

theorem Can.tensor (ha : Smooth a) (hb : Differentiable ℝ b) :
    Can (fun x L => a L*b x) := by
  let p := fun x => ∫ t in (0:ℝ)..x, b t
  have hp (x : ℝ) : HasDerivAt p (b x) x :=
    intervalIntegral.integral_hasDerivAt_right (hb.continuous.intervalIntegrable _ _)
      hb.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuous.continuousAt
  refine ⟨⟨fun x L => a L*p x,fun x L => a L*b x,fun x L => deriv a L*p x,
    fun x L => a L*deriv b x,fun x L => deriv a L*b x,fun x L => deriv (deriv a) L*p x,
    ?_,?_,?_⟩,?_,fun _ _ => rfl⟩
  · intro u v t k h hu hv
    exact (((ha.d₁ _).comp t hv).mul ((hp _).comp t hu)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  · intro u v t k h hu hv
    exact (((ha.d₁ _).comp t hv).mul ((hb _).hasDerivAt.comp t hu)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  · intro u v t k h hu hv
    exact (((ha.d₂ _).comp t hv).mul ((hp _).comp t hu)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  exact fun x l => ⟨_,(ha.d₂ l).mul_const _,(hp x).const_mul _⟩

theorem Can.eq (hs : Can s) (h : ∀ x L, s x L = g x L) : Can g := by
  rw [← show s = g from funext fun x => funext (h x)]
  exact hs

#print axioms Can.tensor
end AppendixE.Odds.Arc
