import ERefitReceiver
import EScalarSquare
import ESpacingLaw
import EUnit
import EAtlasInner
import EHCM1Output
import EHCM2Output
import EStageLine0
import EStageLine1
import EStageLine2
import EStageLine3
import EHCM0All
import EHCM1All
import EHCM2All

/-! The comparison has no inputs from numerical verification. The lower
bound needs measurability and optimality of the fitted pair. The sharper
stability statement also uses the published feasible upper bound. -/
noncomputable section
namespace AppendixABCDE
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD AppendixE AppendixE.Lane
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

theorem comparison : GaussianComparison := by
  have hp := pages_valid verified0 verified1 verified2 verified3
  intro f x hx y hy
  cases f
  · exact Window0.fits (hp .inner) Window0.checkedOutput hx hy
  · exact Window1.fits (hp .outer) Window1.checkedOutput hx hy
  · exact Window2.fits (hp .terminal) Window2.checkedOutput hx hy

theorem pair_test : Price.PairTest := AppendixE.pair_test comparison

variable {S U g : ℝ → ℝ}

theorem lower (hs : Measurable S) (ho : Minimizes S (receiver S)) :
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) :=
  AppendixE.lower comparison hs ho

theorem original (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) : Price.Result S :=
  Price.from_pair_test pair_test hs ho hb

theorem of_feasible (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hu : Measurable U) (hg : Measurable g)
    (hb : J U g ≤ ENNReal.ofReal 0.16692231009566) : Price.Result S :=
  stability_of_feasible comparison hs ho hu hg hb

theorem scalar_square (f : Face) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (hy : y ∈ Set.Icc (-1) 1) :
    let e := Fit.Compare.edge f x y
    let a := Fit.Compare.triple f x y
    sigma e.z + mu e.z*(e.d - Ref.delta e.z)^2 < Fit.Compare.score e f a :=
  Fit.Compare.scalar_square comparison f hx hy

/-- The minimizing receiver in this statement is completely arbitrary. -/
theorem minimizer_lower (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g) :
    ENNReal.ofReal 0.1669091 ≤ J S g := by
  obtain ⟨hm,he⟩ := Receiver.optimal hs hg ho
  exact (lower hs hm).trans_eq he

theorem all_policies
    (h : ∃ T k : ℝ → ℝ, Measurable T ∧ Measurable k ∧ Minimizes T k)
    (hs : Measurable S) (hg : Measurable g) :
    ENNReal.ofReal 0.1669091 ≤ J S g := by
  obtain ⟨T,k,ht,hk,ho⟩ := h
  exact (minimizer_lower ht hk ho).trans (ho S g hs hg)

theorem at_minimizer (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g)
    (hb : J S g ≤ ENNReal.ofReal 0.16692231009566) :
    J S (receiver S) = J S g ∧ Price.Result S := by
  obtain ⟨hm,he⟩ := Receiver.optimal hs hg ho
  exact ⟨he,original hs hm (he.le.trans hb)⟩

theorem stability {k : ℝ → ℝ}
    (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g)
    (hu : Measurable U) (hk : Measurable k)
    (hb : J U k ≤ ENNReal.ofReal 0.16692231009566) :
    J S (receiver S) = J S g ∧ Price.Result S :=
  at_minimizer hs hg ho ((ho U k hu hk).trans hb)

#print axioms scalar_square
#print axioms minimizer_lower
#print axioms at_minimizer
#print axioms stability

#print axioms comparison
#print axioms pair_test
#print axioms lower
#print axioms all_policies
#print axioms original
#print axioms of_feasible
end AppendixABCDE
