import ERay

/-! The exterior amount in the last group of a ray is kept separate
from all pairwise comparisons, including the charge for a short pair. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixD Fit Price
set_option maxHeartbeats 2000000
variable {S g : ℝ → ℝ} {m p q z : ℝ} {l : List Edge}

def endStart : List Edge → ℝ → ℝ
  | [], p => p
  | e::t, _ => endStart t e.q

def endMean : List Edge → ℝ → ℝ
  | [], z => z
  | e::t, _ => endMean t e.w

def out (l : List Edge) (q z : ℝ) := exterior (endMean l z) (endpoint l q)

theorem ends (hr : Recorded S g m p q z l) :
    p ≤ endStart l p ∧ endStart l p < endpoint l q ∧
    ∃ y, Exterior S g y (endStart l p) (endpoint l q) (endMean l z) ∧
      Last S g y (endpoint l q) (endMean l z) := by
  induction hr with
  | stop h last => exact ⟨le_rfl,h.seg.left.trans h.seg.right,_,h,last⟩
  | step h _ _ ih => exact ⟨(h.seg.left.trans h.seg.right).le.trans ih.1,ih.2⟩

theorem first (hr : Recorded S g m p q z l) (hz : z < 7.30) :
    ∃ n s w t, l = ⟨p,q,s,z,w⟩::t ∧ Recorded S g n q s w t := by
  cases hr with
  | stop _ h => exact (hz.not_ge h.mean.1).elim
  | step _ _ rest => exact ⟨_,_,_,_,rfl,rest⟩

theorem run_eq (e : Edge) (t : List Edge) (q z : ℝ) :
    netPrice e + runPrice t e.q e.s e.w =
      total netPrice (e::t) + tailPrice (e::t) +
        0.16691*Short.surv (endpoint (e::t) q) - out (e::t) q z := by
  induction t generalizing e q z with
  | nil =>
    simp only [total_cons,total_nil,runPrice,tailPrice,endpoint,out,endMean,final_eq]
    ring
  | cons a t ih =>
    have ht := ih a e.s e.w
    simp only [total_cons,tailPrice,runPrice,endpoint,out,endMean] at ht ⊢
    linarith only [ht]

#print axioms ends
#print axioms run_eq
end AppendixE.Fold
