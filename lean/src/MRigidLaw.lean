import MRigidIdentity
import MRigidPoly
import MRigidAction

/-! Proposition 3.1 for joint laws. The common part may be any nonzero
measure dominated by both laws. It need not have a density. -/
noncomputable section
namespace MainPaper.Rigid
open MeasureTheory Set Filter AppendixA AppendixF
set_option maxHeartbeats 1500000

variable {P Q R : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {a : ℝ}

/-- Equality on a common part identifies the stationary inverse globally.
Only the first law needs an atomless state marginal. -/
theorem same_inverse [IsProbabilityMeasure Q] [NullSingletonClass P.fst]
    (hp : Stationary a P) (hq : Stationary a Q)
    (hr : R ≠ 0) (h₁ : R ≤ P) (h₂ : R ≤ Q) :
    inverse a P.snd = inverse a Q.snd := by
  obtain ⟨f,hf,ef⟩ := entire_inverse a P.snd
  obtain ⟨g,hg,eg⟩ := entire_inverse a Q.snd
  have e : f = g := by
    by_contra h
    have : NullSingletonClass P.snd := hp.action_diffuse
    have hn : ∀ᵐ p ∂P, f ↑p.2 ≠ g ↑p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (entire_ne_ae hf hg h P.snd)
    have : (ae R).NeBot := ae_neBot.mpr hr
    obtain ⟨p,hne,hx,hy⟩ := ((hn.filter_mono (ae_mono h₁)).and
      ((hp.relation.filter_mono (ae_mono h₁)).and
       (hq.relation.filter_mono (ae_mono h₂)))).exists
    exact hne (by rw [ef,eg,← hx,← hy])
  funext s
  exact Complex.ofReal_injective (by rw [← ef,← eg,e])

/-- Identification of stationary state-action laws from any common part. -/
theorem joint_identification [IsProbabilityMeasure Q] [NullSingletonClass P.fst]
    (hp : Stationary a P) (hq : Stationary a Q)
    (hr : R ≠ 0) (h₁ : R ≤ P) (h₂ : R ≤ Q) : P = Q := by
  have hi := same_inverse hp hq hr h₁ h₂
  have hμ : P.snd = Q.snd := by
    apply action_eq hp.moment hq.moment
    intro s
    have he := congrFun hi s
    unfold inverse at he
    exact (div_left_inj' (show 2*a ≠ 0 from (mul_pos two_pos hp.pos).ne')).mp
      (add_left_cancel he)
  exact hp.reconstruct.symm.trans (by rw [hμ]; exact hq.reconstruct)

/-- A polynomial matching a stationary law on a set of positive probability
has degree one and agrees with the action almost surely. -/
theorem polynomial_identification [NullSingletonClass P.fst] (hp : Stationary a P)
    (q : Polynomial ℝ) (hq : 0 < P {p | p.2 = q.eval p.1}) :
    q.natDegree = 1 ∧ (∃ k b : ℝ, k ≠ 0 ∧ ∀ x : ℝ, q.eval x = k*x+b) ∧
      ∀ᵐ p ∂P, p.2 = q.eval p.1 := by
  obtain ⟨f,hf,ef⟩ := entire_inverse a P.snd
  have e : f ∘ cpoly q = id := by
    by_contra h
    have hn : ∀ᵐ p ∂P, (f ∘ cpoly q) ↑p.1 ≠ id (p.1 : ℂ) :=
      ae_of_ae_map measurable_fst.aemeasurable
        (entire_ne_ae (hf.comp (cpoly_diff q)) differentiable_id h P.fst)
    apply hq.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hn,hp.relation] with p hne hx
    intro hm
    change p.2 = q.eval p.1 at hm
    exact hne (by rw [Function.comp_apply,cpoly_real,← hm,ef,← hx,id_eq])
  obtain ⟨hd,ha,he⟩ := polynomial_left hf q (congrFun e)
  refine ⟨hd,ha,?_⟩
  filter_upwards [hp.relation] with p hp'
  exact he _ _ (by rw [ef,← hp'])
end MainPaper.Rigid
