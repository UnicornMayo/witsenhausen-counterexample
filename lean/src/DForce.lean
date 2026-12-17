import DIntervene
import DForceInteraction

/-! At the given outward threshold no maximizing tail improvement is
needed. One feasible constant action has already saved more than the
overlap penalty, contradicting optimality. -/
noncomputable section
namespace AppendixD.Force
open AppendixA Set
set_option maxHeartbeats 1000000

theorem excluded {S g : ℝ → ℝ} {a y : ℝ}
    (hg : Estimator g) (hy : Accurate g y) (hs : Measurable S)
    (hm : ∀ x, Minimum g x (S x)) (ht : Optimal S g)
    (hl : 7.50 ≤ y) (hu : y ≤ 25.22)
    (ha : y-a ≤ 4.35) (hb : ∀ x, x < a → S x ≤ y-4.75)
    (hshort : ∀ x ∈ Ioo y (y+4.40), Short g y x (S x))
    (he : ∃ s, Short g y (y+4.40) s) : False := by
  obtain ⟨u,v,h⟩ := mix_ex hl hu
  obtain ⟨s,hs'⟩ := he
  have hP : Prefix S g y a := ⟨hg,hy,hm,ha,hb,hshort⟩
  obtain ⟨hc,hc'⟩ := hP.interaction hs h
  have ho := ht.intervene hs hg (y+4.40) (y+8.20) h.right_pos hc
  exact (not_lt_of_ge (le_trans (old_cost hg hy hs' ht.finite hl) ho)) hc'

#print axioms excluded
end AppendixD.Force
