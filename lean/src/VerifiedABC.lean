import VerifiedA
import VerifiedB
import Certified

/-! Application of the verified finite Appendix C result to the continuous
risk of an estimator. No table premise remains. -/
noncomputable section
namespace AppendixABC
open AppendixA AppendixB AppendixC.Source Grid MeasureTheory ProbabilityTheory
variable {g : ℝ → ℝ}
set_option maxHeartbeats 1500000

def Certificate (g : ℝ → ℝ) :=
  ∃ (n : ℕ) (Z : Family g (Fin (n+1))) (B : Book (Fin (n+1))),
    n+1 ≤ 14 ∧ StrictMono Z.z ∧ Z.Realizes B ∧ B.Conclusion 0 (Fin.last n) ∧
    B.comparison 0 (Fin.last n) ≤ restrictedValue g

theorem alternatives (hg : Estimator g) :
    0.1670340399629289185 ≤ restrictedValue g ∨ Certificate g := by
  rcases continuous_comparison hg with ⟨_,he⟩|⟨n,Z,B,hb,hz,hr,hi⟩
  · have h₀ := certified_empty
    have hf := certified_graph.failures.2 _ h₀.2.1
    exact Or.inl ((scaled_bound hf (by norm_num)).trans (h₀.2.2.trans he))
  · have hchain : Chain (Fin (n+1)) Finset.univ B.edges 0 (Fin.last n) :=
      hr.1.symm ▸ OrderedList.chain n
    exact Or.inr ⟨n,Z,B,hb,hz,hr,B.conclusions _ _ hchain,hi _ weights_ok⟩

theorem gaussian_lower (hg : Estimator g) :
    0.1665333834297198835 ≤ restrictedValue g := by
  rcases alternatives hg with h|⟨_,_,_,_,_,_,hc,he⟩
  · linarith
  exact hc.pathMin.trans (hc.transfer.trans he)

theorem control_lower (hg : Estimator g) (S : ℝ → ℝ)
    (hc : Integrable (fun x => cost g x (S x)) (gaussianReal 0 25)) :
    0.1665333834297198835 ≤ ∫ x, cost g x (S x) ∂gaussianReal 0 25 :=
  (gaussian_lower hg).trans (sender_bound hg S hc)

theorem localization (hg : Estimator g) (hb : restrictedValue g ≤ 0.16692231009566) :
    ∃ (n : ℕ) (Z : Family g (Fin (n+1))) (B : Book (Fin (n+1))),
      n+1 ≤ 14 ∧ StrictMono Z.z ∧ Z.Realizes B ∧ B.Conclusion 0 (Fin.last n) ∧
      B.comparison 0 (Fin.last n) ≤ restrictedValue g ∧
      0.2231 < B.passMass 0 (Fin.last n) ∧
      (∃ o, 0 < B.law.w o ∧ ¬ B.Violates 0 (Fin.last n) o) := by
  rcases alternatives hg with h|⟨n,Z,B,hn,hz,hr,hc,he⟩
  · linarith
  exact ⟨n,Z,B,hn,hz,hr,hc,he,(hc.probability (he.trans hb)).1,hc.existsPass (by linarith)⟩

#print axioms alternatives
#print axioms gaussian_lower
#print axioms control_lower
#print axioms localization
end AppendixABC

namespace AppendixABC
open AppendixB MeasureTheory ProbabilityTheory
variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {g : ℝ → ℝ}

/-- For any joint law of X and V with the specified Gaussian initial state,
and an independent standard Gaussian observation error, every measurable
receiver incurs at least the graph lower bound. -/
theorem joint_lower (hx : P.map Prod.fst = gaussianReal 0 25) (hg : Measurable g)
    (hc : Integrable (raw g) (P.prod (gaussianReal 0 1))) :
    0.1665333834297198835 ≤ ∫ p, raw g p ∂P.prod (gaussianReal 0 1) :=
  joint_transfer (fun _ hf => gaussian_lower hf) hx hg hc

theorem full_lower (hx : P.map Prod.fst = gaussianReal 0 25) (hg : Measurable g) :
    ENNReal.ofReal 0.1665333834297198835 ≤
      ∫⁻ p, ENNReal.ofReal ((1/25)*(p.1.2-p.1.1)^2+(p.1.2-g (p.1.2+p.2))^2)
       ∂P.prod (gaussianReal 0 1) :=
  extended_transfer (fun _ hf => gaussian_lower hf) hx hg
#print axioms joint_lower
#print axioms full_lower
end AppendixABC
