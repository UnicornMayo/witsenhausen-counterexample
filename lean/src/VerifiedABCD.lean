import AppendixDMain
import DLocation
import VerifiedABC

/-! The center spacings, passing draw, Gaussian identities, pointwise
response and numerical comparisons are now conclusions. -/
noncomputable section
namespace AppendixABCD
open AppendixA AppendixB AppendixD MeasureTheory
variable {S g : ℝ → ℝ} {m : ℝ}

def Jfail : ℝ := 0.1670340399629289185

theorem localization (hg : Estimator g) (hb : restrictedValue g < Jfail) :
    Location g ∧ ExteriorLow g := by
  rcases AppendixABC.alternatives hg with he|⟨n,Z,B,_,hz,hr,hc,hi⟩
  · exact (hb.not_ge he).elim
  obtain ⟨o,_,ho⟩ := hc.existsPass (hi.trans_lt hb)
  exact Passing.locate hg hz hr o ho

def receiver (S : ℝ → ℝ) := Bayes.fit Bayes.source S
def objective (S : ℝ → ℝ) := ∫ x, cost (receiver S) x (S x) ∂Bayes.source

theorem centers (hs : Measurable S) (ho : Force.Optimal S (receiver S))
    (hb : objective S < Jfail) : Location (receiver S) ∧ ExteriorLow (receiver S) := by
  have hg := (Bayes.fitted_source hs).regular
  exact localization hg ((sender_bound hg S ho.finite).trans_lt hb)

/-- For a globally optimal measurable sender and its fitted estimator,
the published strict failure threshold suffices for all of Appendix D. -/
theorem verified (hs : Measurable S) (ho : Force.Optimal S (receiver S))
    (hb : objective S < Jfail) :
    ∃ T : ℝ → ℝ, Version S T (receiver S) ∧
      (∃ m, Center (receiver S) m ∧ |m| < 3.50) ∧
      ∀ m, Center (receiver S) m → |m| < 3.50 → Continued T (receiver S) m :=
  AppendixD.verified hs ho (centers hs ho hb).1

theorem all_representatives (hs : Measurable S) (ho : Force.Optimal S (receiver S))
    (hb : objective S < Jfail) {T : ℝ → ℝ} (he : T =ᵐ[Bayes.source] S)
    (ht : ∀ x, Minimum (receiver S) x (T x)) (hc : Center (receiver S) m)
    (hm : |m| < 3.50) : Continued T (receiver S) m :=
  AppendixD.all_representatives hs ho (centers hs ho hb).1 he ht hc hm

theorem feasible_bound (hs : Measurable S) (ho : Force.Optimal S (receiver S))
    (hb : objective S ≤ 0.16692231009566) :
    ∃ T : ℝ → ℝ, Version S T (receiver S) ∧
      (∃ m, Center (receiver S) m ∧ |m| < 3.50) ∧
      ∀ m, Center (receiver S) m → |m| < 3.50 → Continued T (receiver S) m :=
  verified hs ho (hb.trans_lt (by unfold Jfail; norm_num))

#print axioms localization
#print axioms centers
#print axioms verified
#print axioms all_representatives
#print axioms feasible_bound
end AppendixABCD

namespace AppendixABCD
open AppendixA AppendixB AppendixD MeasureTheory
open scoped ENNReal
variable {S T g : ℝ → ℝ} {m : ℝ}

/-- The location conclusion also holds for a randomized controlled
state V. Here P is the joint law of the initial state and V. -/
theorem joint_location {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.map Prod.fst = Bayes.source) (hg : Estimator g)
    (hc : Integrable (raw g) (P.prod Bayes.noise))
    (hb : (∫ p, raw g p ∂P.prod Bayes.noise) < Jfail) :
    Location g ∧ ExteriorLow g :=
  localization hg ((independent_bound hg hx (fun _ => rfl) hc).trans_lt hb)

/-- Finiteness and the cost inequality follow from a single strict
bound on the nonnegative product expectation. -/
theorem location_of_cost (hs : Measurable S)
    (hb : J S (receiver S) < ENNReal.ofReal Jfail) :
    Location (receiver S) ∧ ExteriorLow (receiver S) := by
  have hg := (Bayes.fitted_source hs).regular
  have hi := finite_cost hs hg (hb.trans_le le_top)
  unfold receiver at hb
  rw [evaluate hs hg.measurable (Filter.Eventually.of_forall fun _ => hg.int_risk _) hi] at hb
  have hu := (ENNReal.ofReal_lt_ofReal_iff (by unfold Jfail; norm_num : 0 < Jfail)).mp hb
  exact localization hg ((sender_bound hg S hi).trans_lt hu)

/-- The one-switch and central branch conclusions need no sender
optimality. T may be any pointwise best response to the fitted estimator. -/
theorem low_cost_branches (hs : Measurable S) (hb : J S (receiver S) < ENNReal.ofReal Jfail)
    (ht : ∀ x, Minimum (receiver S) x (T x)) (hm : NearestZero (receiver S) m) :
    CentralBranches T (receiver S) m := by
  have hh := (location_of_cost hs hb).1
  have hg := (Bayes.fitted_source hs).regular
  exact central_branches hg hh ht hm.1 (hm.small hh hg)

/-- Main application of all four appendices. S is measurable, its
fitted pair is optimal, and its product expectation is below Jfail. -/
theorem original (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) < ENNReal.ofReal Jfail) :
    (∃ m, NearestZero (receiver S) m) ∧ ∃ T, RegularVersion S T (receiver S) :=
  AppendixD.original hs ho (hb.trans_le le_top) (location_of_cost hs hb).1

theorem original_any (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) < ENNReal.ofReal Jfail)
    (he : T =ᵐ[Bayes.source] S) (ht : ∀ x, Minimum (receiver S) x (T x))
    (hm : NearestZero (receiver S) m) :
    CentralBranches T (receiver S) m ∧ Continued T (receiver S) m :=
  AppendixD.original_any hs ho (hb.trans_le le_top) (location_of_cost hs hb).1 he ht m hm

/-- Equivalently, one feasible comparison suffices for the cost input. -/
theorem of_feasible (hs : Measurable S) (ho : Minimizes S (receiver S))
    (ht : Measurable T) (hg : Measurable g)
    (hb : J T g ≤ ENNReal.ofReal 0.16692231009566) :
    (∃ m, NearestZero (receiver S) m) ∧ ∃ U, RegularVersion S U (receiver S) := by
  apply original hs ho
  exact ((ho T g ht hg).trans hb).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by unfold Jfail; norm_num : 0 < Jfail)).mpr
      (by unfold Jfail; norm_num))
#print axioms joint_location
#print axioms location_of_cost
#print axioms low_cost_branches
#print axioms original
#print axioms original_any
#print axioms of_feasible
end AppendixABCD

namespace AppendixABCD
open AppendixA AppendixB AppendixD MeasureTheory
open scoped ENNReal

/-- Fitted estimator for a joint law of the initial state and action.
The sender may randomize. The noise is independent of both variables. -/
def jointReceiver (P : Measure (ℝ × ℝ)) := Bayes.fit (P.map Prod.snd) id

def jointJ (P : Measure (ℝ × ℝ)) (g : ℝ → ℝ) :=
  ∫⁻ p, ENNReal.ofReal (raw g p) ∂P.prod Bayes.noise

/-- The central branch theorem only needs the cost bound on (X,V), not
that V is a function of X or that the sender is a best response. -/
theorem joint_branches {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) < ENNReal.ofReal Jfail) :
    Location (jointReceiver P) ∧ ExteriorLow (jointReceiver P) ∧
      (∃ m, NearestZero (jointReceiver P) m) ∧
      (∃ T : ℝ → ℝ, ∀ x, Minimum (jointReceiver P) x (T x)) ∧
      ∀ T : ℝ → ℝ, (∀ x, Minimum (jointReceiver P) x (T x)) →
        ∀ m, NearestZero (jointReceiver P) m → CentralBranches T (jointReceiver P) m := by
  let : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hg : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  have hh := hg.measurable
  have hm : Measurable (raw (jointReceiver P)) := by unfold raw; fun_prop
  have hn (p) : 0 ≤ raw (jointReceiver P) p := by unfold raw; positivity
  have hi : Integrable (raw (jointReceiver P)) (P.prod Bayes.noise) :=
    ⟨hm.aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr (hb.trans_le le_top)⟩
  unfold jointJ at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hb
  have hj := (ENNReal.ofReal_lt_ofReal_iff (by unfold Jfail; norm_num : 0 < Jfail)).mp hb
  obtain ⟨hw,he⟩ := joint_location hx hg hi hj
  exact ⟨hw,he,hw.select_nearest hg,(best_branches hg hw).1,
    fun _ ht _ h => central_branches hg hw ht h.1 (h.small hw hg)⟩

#print axioms joint_branches
end AppendixABCD
