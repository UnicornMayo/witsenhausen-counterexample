import DResponse
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.LeftRightLim

/-! Monotone optimal policies. Both one-sided choices minimize everywhere.
At a switch strict increase alone does not force the assigned action to minimize. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set MeasureTheory ProbabilityTheory Bayes Filter Topology
set_option maxHeartbeats 1500000
variable {S T g : ℝ → ℝ} {x a b : ℝ}

theorem source_ac : source ≪ volume := gaussianReal_absolutelyContinuous 0 (by norm_num)

theorem dense_best (hx : ∀ᵐ z ∂source, Minimum g z (S z)) (h : a < b) :
    ∃ z ∈ Ioo a b, Minimum g z (S z) := by
  have ha : volume ≪ source := gaussianReal_absolutelyContinuous' 0 (by norm_num)
  have hb := ae_iff.mp (ha.ae_le hx)
  by_contra! hn
  have hu : volume (Ioo a b) = 0 :=
    measure_mono_null (fun t ht => hn t ht) hb
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr h)).ne' hu

theorem best_limit {v : ℝ} {s : Set ℝ} (hg : Estimator g)
    (he : Tendsto S (𝓝[s] x) (𝓝 v))
    (hr : ∃ᶠ t in 𝓝[s] x, Minimum g t (S t)) :
    Minimum g x v := by
  have hc : Continuous (risk g) := continuous_iff_continuousAt.mpr
    fun y => (hg.risk_diff y).continuousAt
  have ht : Tendsto (fun t => t) (𝓝[s] x) (𝓝 x) := nhdsWithin_le_nhds
  intro u
  by_contra! h
  have h1 : Tendsto (fun t => cost g t u) (𝓝[s] x) (𝓝 (cost g x u)) := by
    unfold cost
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub ht).pow 2)).add tendsto_const_nhds
  have h2 : Tendsto (fun t => cost g t (S t)) (𝓝[s] x) (𝓝 (cost g x v)) := by
    unfold cost
    exact (tendsto_const_nhds.mul ((he.sub ht).pow 2)).add ((hc.tendsto v).comp he)
  exact hr ((h1.eventually_lt h2 h).mono fun t hh hm => hh.not_ge (hm u))

theorem minimum_limits (hg : Estimator g) (hs : Monotone S)
    (hx : ∀ᵐ z ∂source, Minimum g z (S z)) (x : ℝ) :
    Minimum g x (Function.leftLim S x) ∧ Minimum g x (Function.rightLim S x) := by
  constructor
  · apply best_limit hg (hs.tendsto_leftLim x)
    intro hn
    obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
    obtain ⟨z,hz,hm⟩ := dense_best hx (mem_Iio.mp ha)
    exact ha' hz hm
  · apply best_limit hg (hs.tendsto_rightLim x)
    intro hn
    obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
    obtain ⟨z,hz,hm⟩ := dense_best hx (mem_Ioi.mp ha)
    exact ha' hz hm

theorem response_limits (hs : Monotone S)
    (hm : ∀ y, g y = ∫ x, S x ∂posterior source S y)
    (hx : ∀ᵐ z ∂source, Minimum g z (S z)) :
    Function.leftLim S =ᵐ[source] S ∧ Function.rightLim S =ᵐ[source] S ∧
      Response (Function.leftLim S) g ∧ Response (Function.rightLim S) g := by
  have hh : g = fit source S := funext hm
  have hg := (fitted_of_mean hs.measurable hm).regular
  have hc : ∀ᵐ x ∂source, ContinuousAt S x := by
    filter_upwards [source_ac.ae_le (hs.countable_not_continuousAt.ae_notMem volume)] with x hx'
    exact not_not.mp hx'
  have hl : Function.leftLim S =ᵐ[source] S :=
    hc.mono fun _ h => hs.continuousWithinAt_Iio_iff_leftLim_eq.mp h.continuousWithinAt
  have hr : Function.rightLim S =ᵐ[source] S :=
    hc.mono fun _ h => hs.continuousWithinAt_Ioi_iff_rightLim_eq.mp h.continuousWithinAt
  have hl' := hh.trans (fit_congr hs.measurable hs.leftLim.measurable hl.symm)
  have hr' := hh.trans (fit_congr hs.measurable hs.rightLim.measurable hr.symm)
  exact ⟨hl,hr,response hs.leftLim.measurable (fun y => congrFun hl' y)
    (fun x => (minimum_limits hg hs hx x).1),
    response hs.rightLim.measurable (fun y => congrFun hr' y)
    (fun x => (minimum_limits hg hs hx x).2)⟩

theorem response_of_one_sided (hs : Monotone S)
    (hm : ∀ y, g y = ∫ x, S x ∂posterior source S y)
    (hx : ∀ᵐ z ∂source, Minimum g z (S z))
    (hc : ∀ x, ContinuousWithinAt S (Iio x) x ∨ ContinuousWithinAt S (Ioi x) x) :
    Response S g := by
  apply response hs.measurable hm
  intro x
  have ht := minimum_limits (fitted_of_mean hs.measurable hm).regular hs hx x
  rcases hc x with hl|hr
  · rw [← hs.continuousWithinAt_Iio_iff_leftLim_eq.mp hl]; exact ht.1
  · rw [← hs.continuousWithinAt_Ioi_iff_rightLim_eq.mp hr]; exact ht.2

/-- A whole interval of minimizing actions would make the analytic stationary
equation constant, although it attains every initial state. -/
theorem skipped_action (hg : Estimator g) (x : ℝ) (hab : a < b) :
    ∃ c ∈ Ioo a b, ¬ Minimum g x c := by
  by_contra! hn
  have ha : AnalyticOnNhd ℝ (station g) univ :=
    fun z _ => station_analytic hg (analytic_of_estimator hg) z
  obtain ⟨z,hz,hz'⟩ := exists_between hab
  have hh : station g =ᶠ[𝓝 z] fun _ => x := by
    filter_upwards [Ioo_mem_nhds hz hz'] with c hc using stationary_at hg (hn c hc)
  have he := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hh
  obtain ⟨v,hv⟩ := minimum_exists hg (x+1)
  have hh' : station g v = x := congrFun he v
  linarith only [hh',stationary_at hg hv]

/-- At any tie, strict increase of the assigned policy still allows an
intermediate action which does not minimize at that state. -/
theorem switch_obstruction (hr : Response S g) (ha : Minimum g x a)
    (hb : Minimum g x b) (hab : a < b) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ T =ᵐ[source] S ∧ Fitted source T g ∧
      (∀ᵐ v ∂source, Minimum g v (T v)) ∧ (∀ v, v ≠ x → T v = S v) ∧
      T x ∈ Ioo a b ∧ ¬ Minimum g x (T x) := by
  have hg := hr.fit.regular
  obtain ⟨c,hc,hn⟩ := skipped_action hg x hab
  let T := Function.update S x c
  have h0 : T x = c := Function.update_self _ _ _
  have he : ∀ v, v ≠ x → T v = S v := fun _ h => Function.update_of_ne h _ _
  have ht : StrictMono T := by
    intro y z hyz
    by_cases hy : y = x
    · subst y
      rw [h0,he z hyz.ne']
      exact hc.2.trans (action_order hg hb (hr.best z) hyz)
    rw [he y hy]
    by_cases hz : z = x
    · subst z
      rw [h0]
      exact (action_order hg (hr.best y) ha hyz).trans hc.1
    rw [he z hz]
    exact action_order hg (hr.best y) (hr.best z) hyz
  have hae : T =ᵐ[source] S := by
    filter_upwards [source_ac.ae_le ((Set.countable_singleton x).ae_notMem volume)] with v hv
    exact he _ hv
  have hf := (show g = fit source S from funext hr.fit.mean).trans
    (fit_congr hr.fit.measurable ht.monotone.measurable hae.symm)
  refine ⟨T,ht,hae,fitted_of_mean ht.monotone.measurable (fun y => congrFun hf y),?_,he,?_,?_⟩
  · filter_upwards [hae] with v hv
    rw [hv]
    exact hr.best _
  · rwa [h0]
  · rwa [h0]

#print axioms response_limits
#print axioms response_of_one_sided
#print axioms switch_obstruction
end AppendixD
