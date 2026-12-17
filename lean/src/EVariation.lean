import AElement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Two derivatives along arbitrary real one-parameter paths.
All second derivatives below are derivatives of the first derivative. -/
noncomputable section
namespace AppendixE.Rank
open Set Real Filter Topology
set_option maxHeartbeats 1100000

def Two (f : ℝ → ℝ) (x a b : ℝ) :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) ∧ g x=a ∧ HasDerivAt g b x

variable {f g : ℝ → ℝ} {x a b c d : ℝ}
theorem Two.first (hf : Two f x a b) : HasDerivAt f a x := by
  obtain ⟨u,hv,rfl,_⟩ := hf
  exact hv.self_of_nhds

theorem Two.second (hf : Two f x a b) : HasDerivAt (deriv f) b x := by
  obtain ⟨u,hv,_,hu⟩ := hf
  exact hu.congr_of_eventuallyEq (hv.mono fun _ h => h.deriv)

theorem Two.adjust (hf : Two f x a b) (h : a=c) (k : b=d) : Two f x c d := h ▸ k ▸ hf

theorem Two.add (hf : Two f x a b) (hg : Two g x c d) :
    Two (fun t => f t + g t) x (a+c) (b+d) := by
  obtain ⟨u,hv,rfl,hu⟩ := hf
  obtain ⟨v,hw,rfl,hg⟩ := hg
  exact ⟨fun t => u t+v t,(hv.and hw).mono fun _ h => h.1.add h.2,rfl,hu.add hg⟩

theorem Two.sub (hf : Two f x a b) (hg : Two g x c d) :
    Two (fun t => f t - g t) x (a-c) (b-d) := by
  obtain ⟨u,hv,rfl,hu⟩ := hf
  obtain ⟨v,hw,rfl,hg⟩ := hg
  exact ⟨fun t => u t-v t,(hv.and hw).mono fun _ h => h.1.sub h.2,rfl,hu.sub hg⟩

theorem Two.neg (hf : Two f x a b) : Two (fun t => -f t) x (-a) (-b) := by
  obtain ⟨u,hv,rfl,hu⟩ := hf
  exact ⟨fun t => -u t,hv.mono fun _ h => h.neg,rfl,hu.neg⟩

theorem Two.mul (hf : Two f x a b) (hg : Two g x c d) :
    Two (fun t => f t * g t) x (a*g x+f x*c) (b*g x+2*a*c+f x*d) := by
  obtain ⟨u,hv,rfl,hu⟩ := hf
  obtain ⟨v,hw,rfl,hg⟩ := hg
  refine ⟨fun t => u t*g t+f t*v t,(hv.and hw).mono fun _ h => h.1.mul h.2,rfl,?_⟩
  exact ((hu.mul hw.self_of_nhds).add (hv.self_of_nhds.mul hg)).congr_deriv (by ring)

theorem Two.comp (hf : Two f x a b) (hg : Two g (f x) c d) :
    Two (fun t => g (f t)) x (c*a) (d*a^2+c*b) := by
  obtain ⟨u,hv,rfl,hu⟩ := hf
  obtain ⟨v,hw,rfl,hg⟩ := hg
  have ht := hv.self_of_nhds
  refine ⟨fun t => v (f t)*u t,?_,rfl,?_⟩
  · filter_upwards [hv,ht.continuousAt.eventually hw] with t ht' ht''
    exact ht''.comp t ht'
  exact ((hg.comp x ht).mul hu).congr_deriv (by simp only [Function.comp_apply]; ring)

theorem Two.log (hf : Two f x a b) (hp : 0 < f x) :
    Two (fun t => Real.log (f t)) x (a/f x) (b/f x-(a/f x)^2) := by
  obtain ⟨u,hv,rfl,hu⟩ := hf
  have ht := hv.self_of_nhds
  refine ⟨fun t => u t/f t,?_,rfl,?_⟩
  · filter_upwards [hv,ht.continuousAt.eventually_ne hp.ne'] with t h hn
    exact h.log hn
  exact (hu.div ht hp.ne').congr_deriv (by field_simp)

theorem affine (a b t : ℝ) : Two (fun x => a+b*x) t b 0 :=
  ⟨fun _ => b,Eventually.of_forall fun y =>
    ((hasDerivAt_id' y).const_mul b).const_add a |>.congr_deriv (by ring),
    rfl,hasDerivAt_const _ _⟩

def Along (F X L : ℝ → ℝ → ℝ) :=
  ∀ {u v : ℝ → ℝ} {t p h : ℝ}, HasDerivAt u p t → HasDerivAt v h t →
    HasDerivAt (fun y => F (u y) (v y)) (p*X (u t) (v t)+h*L (u t) (v t)) t

/-- P is a primitive in the mass coordinate, S its density, H its
log-ratio derivative. The mixed derivatives agree. -/
structure Primitive where
  P : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  H : ℝ → ℝ → ℝ
  X : ℝ → ℝ → ℝ
  L : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  p : Along P S H
  s : Along S X L
  h : Along H L Z

namespace Primitive
variable (w : Primitive) {u v : ℝ → ℝ} {t p h k : ℝ}

theorem path (hu : Two u t p 0) (hv : Two v t h k) :
    Two (fun x => w.P (u x) (v x)) t
      (p*w.S (u t) (v t)+h*w.H (u t) (v t))
      (p^2*w.X (u t) (v t)+2*p*h*w.L (u t) (v t)+
        h^2*w.Z (u t) (v t)+k*w.H (u t) (v t)) := by
  obtain ⟨a,ha,rfl,ha'⟩ := hu
  obtain ⟨b,hb,rfl,hb'⟩ := hv
  refine ⟨fun x => a x*w.S (u x) (v x)+b x*w.H (u x) (v x),?_,rfl,?_⟩
  · exact (ha.and hb).mono fun _ q => w.p q.1 q.2
  have hf := ha.self_of_nhds
  have hg := hb.self_of_nhds
  exact ((ha'.mul (w.s hf hg)).add (hb'.mul (w.h hf hg))).congr_deriv (by ring)

end Primitive
#print axioms Primitive.path
end AppendixE.Rank
