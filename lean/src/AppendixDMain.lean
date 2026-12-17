import VerifiedD
import DObjective
import DBestBranches
import DMiddle

/-! Appendix D applied directly to the original product expectation.
The extension to all globally optimal measurable policies changes only
the representative. The selected center need not be unique. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB MeasureTheory
open scoped ENNReal
variable {S T g : ℝ → ℝ}

def RegularVersion (S T g : ℝ → ℝ) :=
  Version S T g ∧
  ∀ m, NearestZero g m → CentralBranches T g m ∧ Continued T g m

theorem original (hs : Measurable S) (ho : Minimizes S (Bayes.fit Bayes.source S))
    (hf : J S (Bayes.fit Bayes.source S) < ∞) (hw : Location (Bayes.fit Bayes.source S)) :
    (∃ m, NearestZero (Bayes.fit Bayes.source S) m) ∧
    ∃ T, RegularVersion S T (Bayes.fit Bayes.source S) := by
  have hg := (Bayes.fitted_source hs).regular
  obtain ⟨T,hv,_,hc⟩ := verified hs (ho.optimal hs hg hf) hw
  refine ⟨hw.select_nearest hg,T,hv,fun m hm => ?_⟩
  have hr : Response T (Bayes.fit Bayes.source S) := hv.2.2.2.2.2
  have hl := hm.small hw hg
  exact ⟨central_branches hg hw hr.best hm.1 hl,hc m hm.1 hl⟩

theorem original_any (hs : Measurable S) (ho : Minimizes S (Bayes.fit Bayes.source S))
    (hf : J S (Bayes.fit Bayes.source S) < ∞) (hw : Location (Bayes.fit Bayes.source S))
    (he : T =ᵐ[Bayes.source] S) (ht : ∀ x, Minimum (Bayes.fit Bayes.source S) x (T x))
    (m : ℝ) (hm : NearestZero (Bayes.fit Bayes.source S) m) :
    CentralBranches T (Bayes.fit Bayes.source S) m ∧ Continued T (Bayes.fit Bayes.source S) m := by
  have hg := (Bayes.fitted_source hs).regular
  have hl := hm.small hw hg
  exact ⟨central_branches hg hw ht hm.1 hl,
    all_representatives hs (ho.optimal hs hg hf) hw he ht hm.1 hl⟩
#print axioms original
#print axioms original_any
end AppendixD
