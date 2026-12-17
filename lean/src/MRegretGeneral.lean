import MRegretPoint
import MRegretMoments

/-! Theorem 4.9. No independence or deterministic representation is
required of the initial state and action. The lower estimate for all
switches at once accepts any common lower bound on jump size. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Set Real
set_option maxHeartbeats 2500000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X V : Ω → ℝ} {γ : ℝ → ℝ} {ι : Type*} [Fintype ι]
  {a D₀ D : ℝ} {S e : ℝ → ℝ}

def regret (P : Measure Ω) (X V : Ω → ℝ) (a : ℝ) (e S : ℝ → ℝ) :=
  ∫ ω, cost a e (X ω) (V ω) - cost a e (X ω) (S (X ω)) ∂P

structure Bounds (P : Measure Ω) (X V : Ω → ℝ) (J : ι → Jump) (a D₀ D r : ℝ) : Prop where
  telescoping : 2*a*(∑ i, (J i).size * distance P X V (J i)) ≤ r
  individual : a/(2*D₀)*(∑ i, (J i).size * share P X V (J i)^2) ≤
    2*a*(∑ i, (J i).size * distance P X V (J i))
  shifted : ∀ δ : ℝ, 0 ≤ δ → (∀ i, δ ≤ (J i).size) →
    a*δ*(∑ i, share P X V (J i))^2/(2*D) ≤ r

omit [IsProbabilityMeasure P] in
theorem Bounds.min_jump [Nonempty ι] {J : ι → Jump} {r : ℝ}
    (h : Bounds P X V J a D₀ D r) (hs : ∀ i, 0 ≤ (J i).size) :
    a*(Finset.univ.inf' Finset.univ_nonempty fun i => (J i).size)*
      (∑ i, share P X V (J i))^2/(2*D) ≤ r :=
  h.shifted _ (Finset.le_inf' _ _ (fun i _ => hs i))
    (fun i => Finset.inf'_le _ (Finset.mem_univ i))

theorem bound (J : ι → Jump) (ha : 0 < a) (hj : ∀ i, (J i).Valid a e)
    (hinj : Function.Injective (fun i => (J i).x))
    (best : ∀ x s, cost a e x (S x) ≤ cost a e x s)
    (h : Density P X γ) (hv : Measurable V) (hi : Integrable X P)
    (hc : Integrable (fun ω => cost a e (X ω) (V ω)-cost a e (X ω) (S (X ω))) P)
    (hd₀ : 0 < D₀) (h₀ : ∀ᵐ x ∂volume, γ x ≤ D₀)
    (hd : 0 < D) (hD : ∀ᵐ t ∂volume, ∑ i, γ ((J i).x+t) ≤ D) :
    Bounds P X V J a D₀ D (regret P X V a e S) := by
  have hs (i : ι) : 0 ≤ (J i).size := sub_nonneg.mpr (hj i).1.le
  have ht : 2*a*(∑ i, (J i).size * distance P X V (J i)) ≤ regret P X V a e S := by
    have hm := fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      (distance_int h.meas hv hi (J i)).const_mul (J i).size
    unfold distance regret
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ hm,← integral_const_mul]
    exact integral_mono ((integrable_finsetSum _ hm).const_mul _) hc
      (fun ω => point J ha hj hinj (X ω) (V ω) (S (X ω)) (best _))
  refine ⟨ht,?_,?_⟩
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hx := single_distance h hv hi (J i) hd₀ h₀
    calc
      _ = (2*a*(J i).size) * (share P X V (J i)^2/(4*D₀)) := by field_simp; ring
      _ ≤ _ := by
        rw [mul_assoc (2*a)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (hs i)) (by positivity)
  intro δ hδ he
  have hsum := summed_distance h hv hi J hd hD
  apply le_trans _ ht
  calc
    _ = 2*a*(δ*((∑ i, share P X V (J i))^2/(4*D))) := by field_simp; ring
    _ ≤ 2*a*(δ*∑ i, distance P X V (J i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hδ) (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (distance_nonneg _ _ _ _))
        (by positivity)

theorem best_meas (ha : 0 < a) (best : ∀ x s, cost a e x (S x) ≤ cost a e x s) :
    Measurable S := by
  have h : Monotone S := by
    intro x y h
    rcases h.eq_or_lt with he|ht
    · rw [he]
    exact minimizing_order ha ht (best x) (best y)
  exact h.measurable

theorem mistakes (J : ι → Jump) (ha : 0 < a)
    (he : Measurable e) (hne : ∀ v, 0 ≤ e v)
    (hj : ∀ i, (J i).Valid a e) (hinj : Function.Injective (fun i => (J i).x))
    (best : ∀ x s, cost a e x (S x) ≤ cost a e x s)
    (h : Density P X γ) (hv : Measurable V) (hX : Integrable (fun ω => (X ω)^2) P)
    (hc : Integrable (fun ω => cost a e (X ω) (V ω)) P)
    (hd₀ : 0 < D₀) (h₀ : ∀ᵐ x ∂volume, γ x ≤ D₀)
    (hd : 0 < D) (hD : ∀ᵐ t ∂volume, ∑ i, γ ((J i).x+t) ≤ D) :
    Bounds P X V J a D₀ D (regret P X V a e S) := by
  have hm := h.meas
  have hs := best_meas ha best
  have hi : Integrable X P := by
    apply ((integrable_const 1).add hX).mono' hm.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs,Pi.add_apply]
    nlinarith only [sq_abs (X ω),sq_nonneg (|X ω|-1),sq_nonneg (X ω)]
  have hw : Integrable (fun ω => cost a e (X ω) (S (X ω))) P := by
    refine hc.mono_nonneg (by unfold cost; fun_prop)
      (ae_of_all _ fun _ => add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (hne _))
      (ae_of_all _ fun _ => best _ _)
  exact bound J ha hj hinj best h hv hi (hc.sub hw) hd₀ h₀ hd hD

#print axioms mistakes
#print axioms Bounds.min_jump
end MainPaper.Cross
