import MRigidLaw

/-! Proposition 3.1 for measurable policies on a common nonatomic state law.
All the stationarity conditions are imposed only almost everywhere. -/
noncomputable section
namespace MainPaper.Rigid
open MeasureTheory Set AppendixA AppendixF
set_option maxHeartbeats 1400000

def law (G : Measure ℝ) (S : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  G.map (fun x => (x,S x))

structure Sender (a : ℝ) (G : Measure ℝ) (S : ℝ → ℝ) : Prop where
  pos : 0 < a
  meas : Measurable S
  moment : Integrable (fun x => (S x)^2) G
  relation : ∀ᵐ x ∂G, x = inverse a (G.map S) (S x)

variable {G : Measure ℝ} {S T : ℝ → ℝ} {a : ℝ}

theorem law_meas (h : Measurable S) : Measurable (fun x => (x,S x)) :=
  measurable_id.prodMk h

theorem law_fst (G : Measure ℝ) (h : Measurable S) : (law G S).fst = G :=
  (Measure.fst_map_prodMk (μ := G) (X := id) h).trans Measure.map_id

theorem law_snd (G : Measure ℝ) (S : ℝ → ℝ) : (law G S).snd = G.map S :=
  Measure.snd_map_prodMk (μ := G) (Y := S) measurable_id

theorem Sender.moment_map (h : Sender a G S) : Integrable (fun v => v^2) (G.map S) :=
  (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
    h.meas.aemeasurable).mpr h.moment

/-- A positive probability of agreement gives a common nonzero submeasure. -/
theorem common_part (hs : Measurable S) (ht : Measurable T)
    (h : 0 < G {x | S x = T x}) :
    ∃ R : Measure (ℝ × ℝ), R ≠ 0 ∧ R ≤ law G S ∧ R ≤ law G T := by
  let E := {x | S x = T x}
  have he : MeasurableSet E := measurableSet_eq_fun hs ht
  have hr : G.restrict E ≠ 0 := mt Measure.restrict_eq_zero.mp h.ne'
  have same : law (G.restrict E) S = law (G.restrict E) T := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem he] with x hx
    exact Prod.ext rfl hx
  refine ⟨law (G.restrict E) S, (Measure.map_ne_zero_iff
    (law_meas hs).aemeasurable).mpr hr,
    Measure.map_mono Measure.restrict_le_self (law_meas hs), ?_⟩
  rw [same]
  exact Measure.map_mono Measure.restrict_le_self (law_meas ht)

theorem ae_eq_of_law_eq (hs : Measurable S) (ht : Measurable T) (he : law G S = law G T) :
    S =ᵐ[G] T := by
  have hall : ∀ᵐ p ∂law G S, p.2 = T p.1 := by
    rw [he]
    apply (ae_map_iff (law_meas ht).aemeasurable
      (measurableSet_eq_fun measurable_snd (ht.comp measurable_fst))).mpr
    exact ae_of_all _ (fun _ => rfl)
  exact ae_of_ae_map (law_meas hs).aemeasurable hall

variable [IsProbabilityMeasure G]

theorem Sender.prob (hs : Sender a G S) : IsProbabilityMeasure (law G S) :=
  Measure.isProbabilityMeasure_map (law_meas hs.meas).aemeasurable

theorem Sender.stationary (hs : Sender a G S) : Stationary a (law G S) := by
  have : IsProbabilityMeasure (G.map S) := Measure.isProbabilityMeasure_map hs.meas.aemeasurable
  refine ⟨hs.pos, by rw [law_snd]; exact hs.moment_map, ?_⟩
  rw [law_snd]
  exact (ae_map_iff (law_meas hs.meas).aemeasurable
    (measurableSet_eq_fun measurable_fst
      ((inverse_continuous a (G.map S)).measurable.comp measurable_snd))).mpr hs.relation

variable [NullSingletonClass G]

omit [IsProbabilityMeasure G] in
theorem Sender.diffuse (hs : Sender a G S) : NullSingletonClass (law G S).fst := by
  rw [law_fst G hs.meas]
  infer_instance

theorem policy_identification (hs : Sender a G S) (ht : Sender a G T)
    (h : 0 < G {x | S x = T x}) : S =ᵐ[G] T := by
  obtain ⟨R,hr,h₁,h₂⟩ := common_part hs.meas ht.meas h
  have := hs.prob
  have := ht.prob
  have := hs.diffuse
  exact ae_eq_of_law_eq hs.meas ht.meas
    (joint_identification hs.stationary ht.stationary hr h₁ h₂)

theorem affine_identification (hs : Sender a G S) (q : Polynomial ℝ)
    (h : 0 < G {x | S x = q.eval x}) :
    q.natDegree = 1 ∧ S =ᵐ[G] (fun x => q.eval x) ∧
      ∃ k b : ℝ, k ≠ 0 ∧ ∀ᵐ x ∂G, S x = k*x+b := by
  have := hs.prob
  have := hs.diffuse
  have hq : 0 < law G S {p | p.2 = q.eval p.1} := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 = q.eval p.1} :=
      measurableSet_eq_fun measurable_snd (q.continuous.measurable.comp measurable_fst)
    rw [law, Measure.map_apply (law_meas hs.meas) hm]
    exact h
  obtain ⟨hd,⟨k,b,hk,hb⟩,he⟩ := polynomial_identification hs.stationary q hq
  have hf : ∀ᵐ x ∂G, S x = q.eval x := ae_of_ae_map (law_meas hs.meas).aemeasurable he
  exact ⟨hd,hf,k,b,hk,hf.mono (fun x hx => hx.trans (hb x))⟩
end MainPaper.Rigid
