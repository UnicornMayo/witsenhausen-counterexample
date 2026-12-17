import DBridge
import DOptimal
import DReflect
import DSlopeFitted
import DAnalytic

/-! Reversing the initial state, action and observation coordinates
preserves both the response conditions and comparison against every
finite-cost measurable competitor. -/
noncomputable section
namespace AppendixD
open Set MeasureTheory ProbabilityTheory AppendixA Bayes
set_option maxHeartbeats 1600000
variable {S g : ℝ → ℝ}

theorem mirror_source : MeasurePreserving (fun x : ℝ => -x) source source := by
  refine ⟨by fun_prop,?_⟩
  unfold source
  rw [gaussianReal_map_neg,neg_zero]

local instance : source.IsNegInvariant := ⟨mirror_source.map_eq⟩

theorem reflect_twice (f : ℝ → ℝ) : reflect (reflect f) = f := by
  funext x
  simp only [reflect,neg_neg]

theorem reflect_measurable (hs : Measurable S) : Measurable (reflect S) := by
  unfold reflect
  fun_prop

theorem reflect_lk (S : ℝ → ℝ) (y x : ℝ) : lk (reflect S) y (-x) = lk S (-y) x := by
  unfold lk reflect
  rw [neg_neg,show y- -S x = -(-y-S x) by ring,phi,phi,neg_sq]

theorem reflect_den (S : ℝ → ℝ) (y : ℝ) : den source (reflect S) y = den source S (-y) := by
  unfold den
  rw [← integral_neg_eq_self (lk (reflect S) y) source]
  simp_rw [reflect_lk]

theorem reflect_fit (hf : Fitted source S g) : Fitted source (reflect S) (reflect g) := by
  apply fitted_of_mean (reflect_measurable hf.measurable)
  intro y
  rw [reflect,hf.mean,posterior_integral hf.measurable,
    posterior_integral (reflect_measurable hf.measurable),reflect_den,
    ← integral_neg_eq_self (fun x => lk (reflect S) y x * reflect S x) source,
    ← neg_div,← integral_neg]
  congr 2
  funext x
  rw [reflect_lk,reflect,neg_neg,mul_neg]

theorem Response.mirror (h : Response S g) : Response (reflect S) (reflect g) := by
  have hf := reflect_fit h.fit
  refine ⟨hf,?_,analytic_of_estimator hf.regular,?_⟩
  · intro x
    simpa only [reflect,neg_neg] using reflect_minimum (h.best (-x))
  intro a b hab
  have : IsProbabilityMeasure (group a b) := group_prob hab
  exact ⟨_,fitted (group a b) hf.measurable⟩

theorem mirror_cost (S g : ℝ → ℝ) (x : ℝ) :
    cost (reflect g) x (reflect S x) = cost g (-x) (S (-x)) := by
  simpa only [reflect,neg_neg] using reflect_cost g (-x) (S (-x))

theorem mirror_riskAt (S g : ℝ → ℝ) (x z : ℝ) :
    riskAt (reflect g) (reflect S x) z = riskAt g (S (-x)) (-z) := by
  simp only [riskAt,err,reflect,neg_add,neg_neg,phi,neg_sq]
  ring

theorem mirror_finite (hi : Integrable (fun x => cost g x (S x)) source) :
    Integrable (fun x => cost (reflect g) x (reflect S x)) source := by
  simp_rw [mirror_cost]
  exact hi.comp_neg

theorem mirror_total (S g : ℝ → ℝ) :
    (∫ x, cost (reflect g) x (reflect S x) ∂source) = ∫ x, cost g x (S x) ∂source := by
  simp_rw [mirror_cost]
  exact integral_neg_eq_self (fun x => cost g x (S x)) source

theorem Force.Optimal.mirror (h : Force.Optimal S g) : Force.Optimal (reflect S) (reflect g) := by
  refine ⟨mirror_finite h.finite,?_⟩
  intro T f hT hf hsec hi
  rw [mirror_total,← mirror_total T f]
  refine h.compare _ _ (reflect_measurable hT) (reflect_measurable hf) ?_ (mirror_finite hi)
  filter_upwards [mirror_source.quasiMeasurePreserving.ae hsec] with x hx
  exact hx.comp_neg.congr (ae_of_all _ fun z => (mirror_riskAt T f x z).symm)

#print axioms Response.mirror
#print axioms Force.Optimal.mirror
end AppendixD
