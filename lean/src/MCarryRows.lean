import MCarrySlice
import MCarryChain
import MCarryStieltjes
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set
set_option maxHeartbeats 1600000

structure Best (Q T F : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  cont : ContinuousOn Q U
  meas : Measurable Q
  inc : MonotoneOn Q U
  ordered : MonotoneOn T U
  right : ∀ u ∈ U, ContinuousWithinAt T (Ici u) u
  minimum : ∀ u ∈ U, ∀ t, F (T u) - 2*a*Q u*T u ≤ F t - 2*a*Q u*t

def cost (Q T F : ℝ → ℝ) (a x : ℝ) :=
  a*(Q x)^2 + F (T x) - 2*a*Q x*T x

namespace Best
variable {Q T F : ℝ → ℝ} {a : ℝ} (b : Best Q T F a)
include b

theorem int_Q {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    IntegrableOn Q (Ioc p q) (dT T) :=
  chain_integrable _ b.cont (fun hp hq => finite_Ioc b.ordered b.right hp hq) hp hq

theorem change_F {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) (hle : p ≤ q) :
    F (T q) - F (T p) = 2*a*∫ x in Ioc p q, Q x ∂dT T :=
  chain _ b.ordered b.cont b.inc (fun hp hq => mass b.ordered b.right hp hq)
    (fun hp hq => finite_Ioc b.ordered b.right hp hq) a b.pos b.minimum hp hq hle

theorem row (D : Shift) {x : ℝ} (hx : x ∈ U) :
    Integrable (slice D Q x) (dT T) ∧
    cost Q (T ∘ D.v.symm) F a x - cost Q T F a x =
      2*a*∫ u, slice D Q x u ∂dT T := by
  have hz := (D.inv_mem_iff x).mpr hx
  unfold cost
  simp only [Function.comp_apply]
  rcases le_total (D.v.symm x) x with h|h
  · rw [along_up D Q h]
    have hi := b.int_Q hz hx
    have hc : IntegrableOn (fun _ => Q x) (Ioc (D.v.symm x) x) (dT T) :=
      integrableOn_const (finite_Ioc b.ordered b.right hz hx)
    refine ⟨(hc.sub hi).integrable_indicator measurableSet_Ioc,?_⟩
    rw [integral_indicator measurableSet_Ioc,integral_sub hc hi,setIntegral_const,
      mass b.ordered b.right hz hx h,smul_eq_mul,mul_sub,← b.change_F hz hx h]
    ring
  · rw [along_down D Q h]
    have hi := b.int_Q hx hz
    have hc : IntegrableOn (fun _ => Q x) (Ioc x (D.v.symm x)) (dT T) :=
      integrableOn_const (finite_Ioc b.ordered b.right hx hz)
    refine ⟨(hi.sub hc).integrable_indicator measurableSet_Ioc,?_⟩
    rw [integral_indicator measurableSet_Ioc,integral_sub hi hc,setIntegral_const,
      mass b.ordered b.right hx hz h,smul_eq_mul,mul_sub,← b.change_F hx hz h]
    ring
end Best
end MainPaper.Carry
