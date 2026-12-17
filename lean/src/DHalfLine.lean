import DCompare

noncomputable section
namespace AppendixD.HalfLine
open MeasureTheory Set AppendixA Bayes Overlap
variable {μ : Measure ℝ} {S g : ℝ → ℝ} {a t : ℝ}

lemma den_map (μ : Measure ℝ) (hs : Measurable S) (y : ℝ) :
    den (μ.map S) id y = den μ S y :=
  integral_map hs.aemeasurable (lk_meas measurable_id y).aestronglyMeasurable

lemma mean_map (μ : Measure ℝ) (hs : Measurable S) (y : ℝ) :
    mean (μ.map S) id y = mean μ S y := by
  have hf : Measurable (fun x => id x * lk id y x) := measurable_id.mul (lk_meas measurable_id y)
  rw [mean,mean,den_map μ hs y,integral_map hs.aemeasurable hf.aestronglyMeasurable]
  rfl

lemma penalty_map (μ ν : Measure ℝ) (hs : Measurable S) (d : ℝ) :
    penalty (μ.map S) ((ν univ) • Measure.dirac d) id id = penalty μ ν S (fun _ => d) := by
  rw [← Measure.map_const ν d]
  unfold penalty charge
  simp_rw [mean_map μ hs, mean_map ν measurable_const, den_map μ hs, den_map ν measurable_const]

/-- D.4 in terms of the action law of the prefix and a point mass of
the original tail mass. The law of U is the pushforward by x ↦ x−t. -/
theorem replacement [IsFiniteMeasure μ] (ho : Optimal μ a S g) (ha : 0 < a)
    (hx : Integrable (fun x => x^2) μ) {w : ℝ} (hp : μ (Ici t) ≠ 0)
    (h : ∀ s, a*w^2 ≤ cost a g t s) (b : ℝ) :
    let U := (ProbabilityTheory.cond μ (Ici t)).map (fun x => x-t)
    a * μ.real (Ici t) * (∫ u, (max (w-u) 0)^2 - (b-u)^2 ∂U) ≤
      penalty ((left μ t).map S) ((μ (Ici t)) • Measure.dirac (t+b)) id id := by
  have hu : Measurable (fun x : ℝ => x-t) := by fun_prop
  have hf : Measurable (fun u : ℝ => (max (w-u) 0)^2 - (b-u)^2) := by fun_prop
  dsimp only
  rw [integral_map hu.aemeasurable hf.aestronglyMeasurable]
  have he := penalty_map (left μ t) (right μ t) ho.sender (t+b)
  rw [right,Measure.restrict_apply_univ] at he
  rw [he]
  exact half_line ho ha hx hp h b
end AppendixD.HalfLine
