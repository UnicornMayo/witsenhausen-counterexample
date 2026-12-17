import BIntegral

/-! Clipping a measurable receiver under the joint law of ((X,V),Z).
Integrability of V² and the actual cost suffice for the limit. -/
noncomputable section
namespace AppendixB
open AppendixA Filter MeasureTheory Topology
set_option maxHeartbeats 1300000

def raw (g : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) :=
  (1/25)*(p.1.2-p.1.1)^2 + (p.1.2-g (p.1.2+p.2))^2

def clipped (g : ℝ → ℝ) (n : ℕ) (y : ℝ) := max (-(n:ℝ)) (min n (g y))

variable {g : ℝ → ℝ} {μ : Measure ((ℝ × ℝ) × ℝ)}

theorem clipped_estimator (hg : Measurable g) (n : ℕ) : Estimator (clipped g n) := by
  refine ⟨by unfold clipped; fun_prop,n,by positivity,?_⟩
  intro y
  have hn : 0 ≤ (n:ℝ) := by positivity
  have h : |clipped g n y| ≤ n := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  linarith only [h,mul_nonneg hn (abs_nonneg y)]

private theorem clip_square (s v n : ℝ) (hn : 0 ≤ n) :
    (s-max (-n) (min n v))^2 ≤ (s-v)^2+s^2 := by
  rcases le_total n v with h|h
  · rw [min_eq_left h,max_eq_right (by linarith)]
    rcases le_total s n with h'|h'
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg (s-v)]
  rw [min_eq_right h]
  rcases le_total (-n) v with k|k
  · rw [max_eq_right k]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [max_eq_left k]
  rcases le_total s (-n) with h'|h'
  · nlinarith [sq_nonneg (s-v)]
  · nlinarith [sq_nonneg s]

theorem raw_clip_bound (g : ℝ → ℝ) (n : ℕ) (p : (ℝ × ℝ) × ℝ) :
    ‖raw (clipped g n) p‖ ≤ raw g p + p.1.2^2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold raw; positivity)]
  unfold raw clipped
  linarith only [clip_square p.1.2 (g (p.1.2+p.2)) n (by positivity)]

theorem raw_clip_eventually (g : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) :
    ∀ᶠ n in atTop, raw (clipped g n) p = raw g p := by
  obtain ⟨N,hN⟩ := exists_nat_gt |g (p.1.2+p.2)|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := abs_le.mp (hN.le.trans (Nat.cast_le.mpr hn))
  unfold raw clipped
  rw [min_eq_right h.2,max_eq_right h.1]

theorem raw_clip_integrable (hg : Measurable g) (hc : Integrable (raw g) μ)
    (hs : Integrable (fun p => p.1.2^2) μ) (n : ℕ) : Integrable (raw (clipped g n)) μ := by
  apply (hc.add hs).mono' _ (Eventually.of_forall (raw_clip_bound g n))
  exact (show Measurable (raw (clipped g n)) by unfold raw clipped; fun_prop).aestronglyMeasurable

theorem raw_clip_converges (hg : Measurable g) (hc : Integrable (raw g) μ)
    (hs : Integrable (fun p => p.1.2^2) μ) :
    Tendsto (fun n => ∫ p, raw (clipped g n) p ∂μ) atTop (𝓝 (∫ p, raw g p ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun p => raw g p + p.1.2^2)
    (fun n => (raw_clip_integrable hg hc hs n).aestronglyMeasurable) (hc.add hs)
    (fun n => Eventually.of_forall (raw_clip_bound g n))
    (Eventually.of_forall fun p => tendsto_nhds_of_eventually_eq (raw_clip_eventually g p))

theorem remove_growth {L : ℝ} (hg : Measurable g) (hc : Integrable (raw g) μ)
    (hs : Integrable (fun p => p.1.2^2) μ)
    (hl : ∀ f, Estimator f → Integrable (raw f) μ → L ≤ ∫ p, raw f p ∂μ) :
    L ≤ ∫ p, raw g p ∂μ :=
  ge_of_tendsto (raw_clip_converges hg hc hs) (Eventually.of_forall fun n =>
    hl _ (clipped_estimator hg n) (raw_clip_integrable hg hc hs n))

/-- The comparison can be conditional on cost below a threshold, including equality of
the threshold with the claimed lower bound. -/
theorem remove_growth_threshold {L U : ℝ} (hg : Measurable g) (hc : Integrable (raw g) μ)
    (hs : Integrable (fun p => p.1.2^2) μ) (hLU : L ≤ U)
    (hl : ∀ f, Estimator f → Integrable (raw f) μ →
      (∫ p, raw f p ∂μ) < U → L ≤ ∫ p, raw f p ∂μ) : L ≤ ∫ p, raw g p ∂μ := by
  apply remove_growth hg hc hs
  intro f hf hi
  rcases lt_or_ge (∫ p, raw f p ∂μ) U with h|h
  · exact hl f hf hi h
  · exact hLU.trans h

/-- A common upper bound with any fixed bounded weight passes to the same limit. -/
theorem weighted_upper {L : ℝ} {ρ : (ℝ × ℝ) × ℝ → ℝ}
    (hg : Measurable g) (hc : Integrable (raw g) μ)
    (hs : Integrable (fun p => p.1.2^2) μ) (hm : Measurable ρ)
    {K : ℝ} (hb : ∀ p, |ρ p| ≤ K)
    (hl : ∀ f, Estimator f → Integrable (raw f) μ → (∫ p, ρ p*raw f p ∂μ) ≤ L) :
    (∫ p, ρ p*raw g p ∂μ) ≤ L := by
  have h : Tendsto (fun n => ∫ p, ρ p*raw (clipped g n) p ∂μ)
      atTop (𝓝 (∫ p, ρ p*raw g p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => K*(raw g p + p.1.2^2))
      ?_ ((hc.add hs).const_mul K) ?_ ?_
    · exact fun n => hm.aestronglyMeasurable.mul (raw_clip_integrable hg hc hs n).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul,Real.norm_eq_abs (ρ p)]
      exact mul_le_mul (hb p) (raw_clip_bound g n p) (norm_nonneg _) ((abs_nonneg _).trans (hb p))
    · refine Eventually.of_forall fun p => tendsto_nhds_of_eventually_eq ?_
      filter_upwards [raw_clip_eventually g p] with n hn
      rw [hn]
  exact le_of_tendsto h (Eventually.of_forall fun n =>
    hl _ (clipped_estimator hg n) (raw_clip_integrable hg hc hs n))

#print axioms remove_growth
#print axioms remove_growth_threshold
#print axioms weighted_upper
end AppendixB
