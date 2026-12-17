import XChart
import XBand
import XFlux

/-! E.10 on the closed comparison domain. Labels at zero may be chosen
independently. The pair estimate itself has no premise about a policy. -/
noncomputable section
namespace WitsExt.Chart
open Set AppendixE AppendixE.Fit.Compare AppendixE.Price
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def Conclusion (e : Edge) (f : Face) : Prop :=
  let a := reference e (witness e f) f
  let g := Price.gradient (objective e f) a
  e.Box a ∧ Denoms a g ∧
    sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 <
      (objective e f (G ∘ a) - e.bill a g)/e.density

/-- The certified scalar comparisons imply feasibility and the actual
objective bound everywhere in the three parameter squares. -/
theorem coverage (h : GaussianComparison) {e : Edge} {f : Face}
    (he : Exact.Square.Band e) (hf : f.Valid e) : Conclusion e f := by
  have ha := he.witness_box hf
  have hw := he.cuts_range ha
  have hd : 0 < e.d := lt_of_lt_of_le (by norm_num) he.gap.1
  have hh := estimated h he hf
  dsimp only at hh
  rw [Flux.exact_gradient hd ha hw,Flux.score_eq hd ha hw] at hh
  exact ⟨ha,coarse_denoms he.mean ha hh.1 hh.2.1,hh.2.2⟩

theorem uniform_test (h : GaussianComparison) {e : Edge} {f : Face}
    (hf : f.Valid e) (hd : e.d ∈ Icc e.floor 8.26) : Conclusion e f :=
  coverage h (band_of_gap hf hd) hf

theorem closed_square (h : GaussianComparison) (f : Face) {x y : ℝ}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) : Conclusion (edge f x y) f := by
  obtain ⟨hf,he,_,_⟩ := coordinates f hx hy
  exact coverage h he hf

/-- Recover the exact interface required by the terminal and movement estimates. -/
theorem pair_test (h : GaussianComparison) : Price.PairTest := by
  intro e he f hf
  obtain ⟨ha,hg,hh⟩ := coverage h (of_admissible he.1) hf
  refine ⟨ha,hg,?_⟩
  have hu := (lt_div_iff₀ e.weight).mp hh
  unfold Edge.base
  linarith only [hu]

#print axioms uniform_test
#print axioms closed_square
#print axioms pair_test
end WitsExt.Chart
