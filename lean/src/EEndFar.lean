import EEndFinal
import EEndVariance
import EEndFarAtomic
import EEndOutgoing

/-! The final price estimate for every physical terminal mean at
or beyond 17. This range has no auxiliary enclosure assumptions. -/
noncomputable section
namespace AppendixE.End.Ref
open Set

theorem far_inputs {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    Late.Outgoing z ∧ Late.Incoming z := by
  obtain ⟨h₁,h₂,h₃⟩ := far_prices hl hu
  obtain ⟨h₄,h₅⟩ := Late.incoming17 hl hu
  obtain ⟨h₆,h₇⟩ := nominal_upper (z:=-z)
    (by rw [abs_neg,abs_of_nonneg (by linarith)];exact hu)
  exact ⟨⟨h₁,h₂,h₃,Late.variance17 hl hu⟩,⟨h₄,by linarith,by linarith,h₅⟩⟩

theorem far {e : Edge} (he : Physical e) (hl : 17 ≤ e.w) :
    -1.46/1000000 ≤ Price.finalPrice e := by
  obtain ⟨h,i⟩ := far_inputs hl (final_switch he).1
  exact final17 he hl h i

def MiddleEstimate := ∀ e : Edge, Physical e → 7.30 ≤ e.w → e.w < 17 →
  -1.46/1000000 ≤ Price.finalPrice e

theorem endEstimate_iff : Price.EndEstimate ↔ MiddleEstimate := by
  refine ⟨fun h e he hl _ => h e he hl,?_⟩
  intro h e he hl
  rcases lt_or_ge e.w 17 with hx|hx
  · exact h e he hl hx
  exact far he hx

#print axioms far
#print axioms endEstimate_iff
end AppendixE.End.Ref
