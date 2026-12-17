import MBridgeBranches
import MRegretResponse
import MRegretRefit

/-! Optimal senders allowing randomization. Equality in the comparison
with any minimizing policy forces pointwise minimization almost surely.
Outside a countable set of states, such a choice is unique. -/
noncomputable section
namespace MainPaper.Branches
open MeasureTheory Set Function Filter Topology AppendixA AppendixB AppendixD AppendixABCD
set_option maxHeartbeats 1800000
variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {S g : ℝ → ℝ}

theorem continuous_unique {x v : ℝ} (hg : Estimator g) (hs : ∀ x, Minimum g x (S x))
    (hc : ContinuousAt S x) (hv : Minimum g x v) : S x = v := by
  apply le_antisymm
  · apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] x ≤ 𝓝 x))
    filter_upwards [self_mem_nhdsWithin] with t ht using (action_order hg (hs t) hv ht).le
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x))
  filter_upwards [self_mem_nhdsWithin] with t ht using (action_order hg hv (hs t) ht).le

/-- The version statement holds for every pointwise minimizing sender
when no deterministic replacement can reduce the finite fixed-estimator cost. -/
theorem graph_of_cost (hx : P.map Prod.fst = Bayes.source)
    (hg : Estimator g) (hf : jointJ P g < ⊤) (hs : ∀ x, Minimum g x (S x))
    (ho : jointJ P g ≤ J S g) : ∀ᵐ p ∂P, S p.1 = p.2 := by
  obtain ⟨_,hl,hi,he⟩ := Cross.response_cost hx hg hf hs
  have hc (x v : ℝ) : Cross.cost (1/25) (risk g) x v = AppendixA.cost g x v := by
    unfold Cross.cost AppendixA.cost
    ring
  simp_rw [hc] at hi he
  rw [le_antisymm hl ho,sub_self] at he
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun p : ℝ × ℝ => sub_nonneg.mpr (hs p.1 p.2)) hi).mp he
  have hu : ∀ᵐ x ∂P.map Prod.fst, ContinuousAt S x := by
    rw [hx]
    have hm := (strict_best hg hs).monotone
    filter_upwards [source_ac.ae_le (hm.countable_not_continuousAt.ae_notMem volume)] with x h
    exact not_not.mp h
  filter_upwards [hz, ae_of_ae_map measurable_fst.aemeasurable hu] with p hp hu'
  change AppendixA.cost g p.1 p.2 - AppendixA.cost g p.1 (S p.1) = 0 at hp
  exact continuous_unique hg hs hu' (fun v => (sub_eq_zero.mp hp).le.trans (hs p.1 v))

omit [IsProbabilityMeasure P] in
theorem receiver_of_graph (hx : P.map Prod.fst = Bayes.source)
    (hs : Measurable S) (he : ∀ᵐ p ∂P, S p.1 = p.2) :
    receiver S = jointReceiver P := by
  have hl : P.map Prod.snd = Bayes.source.map S := by
    rw [← hx,Measure.map_map hs measurable_fst]
    exact Measure.map_congr (he.mono fun _ h => h.symm)
  have : IsProbabilityMeasure (Bayes.source.map S) :=
    Measure.isProbabilityMeasure_map hs.aemeasurable
  funext y
  have hm : Measurable (fun x => Bayes.lk id y x * id x) :=
    (Bayes.lk_meas measurable_id y).mul measurable_id
  rw [receiver,jointReceiver,hl,Bayes.fit,Bayes.fit,
    Bayes.posterior_integral hs,Bayes.posterior_integral measurable_id,
    Bayes.den,Bayes.den,
    integral_map hs.aemeasurable hm.aestronglyMeasurable,
    integral_map hs.aemeasurable (Bayes.lk_meas measurable_id y).aestronglyMeasurable]
  rfl

/-- Theorem 6.6, last assertion, with randomization and arbitrary
measurable initial receiver. Only the comparison against deterministic
policy pairs is needed from global optimality. -/
theorem joint_optimal_version (hx : P.map Prod.fst = Bayes.source)
    (hg : Measurable g)
    (ho : ∀ T h : ℝ → ℝ, Measurable T → Measurable h → jointJ P g ≤ J T h)
    {T k : ℝ → ℝ} (ht : Measurable T) (hk : Measurable k)
    (hb : J T k < ENNReal.ofReal Jfail) :
    (∃ m, NearestZero (jointReceiver P) m) ∧
    ∃ S : ℝ → ℝ, Monotone S ∧ (∀ᵐ p ∂P, S p.1 = p.2) ∧
      receiver S = jointReceiver P ∧ Minimizes S (receiver S) ∧
      (∀ x, Minimum (jointReceiver P) x (S x)) ∧
      ∀ m, NearestZero (jointReceiver P) m → CentralProfile S (jointReceiver P) m := by
  have hf := (ho T k ht hk).trans_lt hb
  have hr := (Cross.joint_refit P hg (hf.trans_le le_top)).1
  have hb' := hr.trans_lt hf
  obtain ⟨hm,⟨S,hs⟩,h⟩ := central_branches hx hb'
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hE : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  obtain ⟨hS,hl,_⟩ := Cross.response_cost hx hE (hb'.trans_le le_top) hs
  have he := graph_of_cost hx hE (hb'.trans_le le_top) hs (hr.trans (ho S _ hS hE.measurable))
  have hg' := receiver_of_graph hx hS he
  refine ⟨hm,S,(h S hs).1.monotone,he,hg',?_,hs,(h S hs).2⟩
  rw [hg']
  exact fun U f hU hF => hl.trans (hr.trans (ho U f hU hF))

#print axioms continuous_unique
#print axioms graph_of_cost
#print axioms receiver_of_graph
#print axioms joint_optimal_version
end MainPaper.Branches
