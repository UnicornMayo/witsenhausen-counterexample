import DTiltValues
noncomputable section
namespace AppendixD
open Real MeasureTheory Set AppendixD.Tilt
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

theorem split_int {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (ha : a ≤ 0) (hb : 0 ≤ b) : (∫ x in Icc a b, f x) =
    (∫ x in Icc a 0, f x) + ∫ x in Icc 0 b, f x := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hb,← intervalIntegral.integral_of_le (ha.trans hb)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

theorem compare_int {f p : ℝ → ℝ} {a b c : ℝ} (hf : Continuous f) (hp : Continuous p)
    (he : (∫ x in Icc a b, p x) = c) (hl : ∀ x ∈ Icc a b, f x ≤ p x) :
    (∫ x in Icc a b, f x) ≤ c :=
  (setIntegral_mono_on (hf.integrableOn_Icc) (hp.integrableOn_Icc) measurableSet_Icc hl).trans he.le

theorem tilt_integral {y : ℝ} (h : y = 7.50 ∨ y = 25.22) :
    (∫ x : ℝ in Icc (-4.35) 4.40, exp (0.64*max x 0-y*x/25-x^2/50)) ≤
    if y = 7.50 then 16.22 else 64.4 := by
  have hc : Continuous (fun x : ℝ => exp (0.64*max x 0-y*x/25-x^2/50)) := by fun_prop
  rw [split_int hc (by norm_num) (by norm_num)]
  rcases h with rfl|rfl
  · refine (add_le_add (compare_int hc (by unfold P6; fun_prop) half1 ?_)
      (compare_int hc (by unfold P6; fun_prop) half2 ?_)).trans (by norm_num)
    · intro x hx
      rw [max_eq_right hx.2,show 0.64*0-7.50*x/25-x^2/50 = (-0.30)*x-x^2/50 by ring]
      apply upper_pos <;> nlinarith [hx.1,hx.2]
    intro x hx
    rw [max_eq_left hx.1,show 0.64*x-7.50*x/25-x^2/50 = 0.34*x-x^2/50 by ring]
    apply upper_pos <;> nlinarith [hx.1,hx.2]
  refine (add_le_add (compare_int hc (by unfold P6; fun_prop) half3 ?_)
    (compare_int hc (by unfold P6; fun_prop) half4 ?_)).trans (by norm_num)
  · intro x hx
    rw [max_eq_right hx.2,show 0.64*0-25.22*x/25-x^2/50 = (-1.0088)*x-x^2/50 by ring]
    apply upper_pos
    · nlinarith [hx.1,hx.2]
    nlinarith [hx.1,sq_nonneg (x+4.35)]
  intro x hx
  rw [max_eq_left hx.1,show 0.64*x-25.22*x/25-x^2/50 = (-0.3688)*x-x^2/50 by ring]
  exact upper_neg (by nlinarith [hx.1])
#print axioms tilt_integral
end AppendixD
