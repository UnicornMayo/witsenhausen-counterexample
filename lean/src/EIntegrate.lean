import EDiscard

/-! Integration at an arbitrary globally minimizing policy. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixD Fit Price
open AppendixA hiding mass
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000

variable {S g : ℝ → ℝ} {p q z m : ℝ} {l r : List Edge}

theorem places (hr : Recorded S g m p q z l) (hz : z < 7.30) :
    l ≠ [] ∧ q ≤ endStart l p ∧ endStart l p < endpoint l q := by
  obtain ⟨n,s,w,t,rfl,h⟩ := first hr hz
  exact ⟨List.cons_ne_nil _ _,(ends h).1,(ends h).2.1⟩

theorem integrated (h : TailCredit) : LocalComparison := by
  intro S T hs _ _ hv m p q z l r _ hr
  have hT := hv.1.2.2.2.2.2
  have ho := hv.1.2.2.2.2.1
  obtain ⟨hn,hl,ha⟩ := places hr.left (by linarith [(abs_le.mp hr.start).1])
  obtain ⟨hn',hu,hd⟩ := places hr.right (by linarith [(abs_le.mp hr.start).2])
  have hp := (reaches hr.right).1
  have hb : -endStart r (-q) ≤ endStart l p := by linarith
  obtain ⟨f,hf,hc⟩ := two_ends (monotone hT) hT.fit.regular (neg_lt_neg ha) hb hd
  rw [neg_neg,neg_neg] at hc
  change costPart T f (-endpoint r (-p)) (endpoint l q) +
    share (reflect T) (reflect _) (endStart r (-q)) (endpoint r (-p)) +
    share T _ (endStart l p) (endpoint l q) ≤
    costPart T _ (-endpoint r (-p)) (endpoint l q) at hc
  have h₁ := both hT hf hr
  have h₂ := finish h hT ho hr.right (fun x hx => hr.physical x (List.mem_append_left _ hx)) hn'
  have h₃ := finish h hT.mirror ho.mirror hr.left
    (fun x hx => hr.physical x (List.mem_append_right _ hx)) hn
  have h₄ := total_cost ho (show -endpoint r (-p) ≤ endpoint l q by linarith)
  rw [policy hs hv] at h₄
  unfold available
  linarith only [h₁,h₂,h₃,h₄,hc]

#print axioms integrated
end AppendixE.Fold
