import DForcePrefix

/-! The overlap penalty for a constant action on the complementary ray. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real Bayes NormalTail AppendixA Overlap
set_option maxHeartbeats 1500000

variable {g S : ℝ → ℝ} {y a u v t : ℝ}

theorem right_mass (y : ℝ) : (right (y+4.40)).real univ = Q ((y+4.40)/5) := by
  simpa only [show 5*((y+4.40)/5) = y+4.40 by ring] using mass ((y+4.40)/5)

theorem Mix.right_pos (h : Mix y u v) : 0 < right (y+4.40) univ := by
  simpa only [show 5*((y+4.40)/5) = y+4.40 by ring] using Force.right_pos h.xpos

theorem centered_mean {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : 0 < μ univ)
    (hs : Measurable S) (y z : ℝ) :
    mean μ (centered y S) z = mean μ S (y+z) - y := by
  have he : lk (centered y S) z = lk S (y+z) := by
    funext t
    unfold lk centered
    rw [show z-(S t-y)=y+z-S t by ring]
  unfold mean den
  rw [he]
  unfold centered
  simp_rw [sub_mul]
  rw [integral_sub (first_int hs _) ((lk_int hs _).const_mul _),integral_const_mul,
    sub_div,mul_div_cancel_right₀ _ (show (∫ x, lk S (y+z) x ∂μ) ≠ 0
      from (pos hm hs _).ne')]

theorem centered_charge {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (d y z : ℝ) :
    Overlap.charge μ ν (centered y S) (fun _ => d) z =
    Overlap.charge μ ν S (fun _ => y+d) (y+z) := by
  have he : (fun _ : ℝ => d) = centered y (fun _ => y+d) := by
    funext t
    unfold centered
    ring
  have hf (f : ℝ → ℝ) (μ₀ : Measure ℝ) :
      den μ₀ (centered y f) z = den μ₀ f (y+z) := by
    unfold den lk centered
    simp_rw [show ∀ t, z-(f t-y)=y+z-f t from fun t => by ring]
  unfold Overlap.charge
  rw [he,centered_mean hn measurable_const,centered_mean hm hs,hf,hf]
  ring

theorem combine {L N A c : ℝ} (hp : 0 ≤ L) (hn : 0 < N) (ha : 0 < A)
    (hc : c ≤ 0.004211) (hl : L ≤ A*N) :
    c * (L^(3/8:ℝ) * N^(1-3/8:ℝ)) ≤ 0.004211 * A^(3/8:ℝ) * N := by
  apply le_trans (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (rpow_nonneg hp _) (rpow_nonneg hn.le _)))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_le_rpow hp hl (by norm_num : 0 ≤ (3/8:ℝ))) (rpow_nonneg hn.le (1-3/8)))
      (by norm_num : (0:ℝ) ≤ 0.004211))
  rw [Real.mul_rpow ha.le hn.le,mul_assoc (A^_),← Real.rpow_add hn,
    add_sub_cancel,Real.rpow_one]
  exact le_of_eq (by ring)

theorem Prefix.interaction (h : Prefix S g y a) (hs : Measurable S) (hm : Mix y u v) :
    Integrable (Overlap.charge (left (y+4.40)) (right (y+4.40)) S
      (fun _ => y+8.20)) volume ∧
    penalty (left (y+4.40)) (right (y+4.40)) S (fun _ => y+8.20) <
      savings ((y+4.40)/5)*Q ((y+4.40)/5) := by
  obtain ⟨hi,hc⟩ := h.control hs hm
  have hh := Overlap.ordered (a:=3/8) (d:=8.20) (left_pos _) hm.right_pos
    (show Measurable (centered y S) from hs.sub_const y)
    (show Measurable (fun _ : ℝ => (8.20:ℝ)) from measurable_const)
    h.ordered (Filter.Eventually.of_forall fun _ => le_rfl)
    (by norm_num) (by norm_num) (by norm_num) hi (integrable_const _)
  have he : Overlap.charge (left (y+4.40)) (right (y+4.40)) (centered y S)
      (fun _ => 8.20) = fun z =>
      Overlap.charge (left (y+4.40)) (right (y+4.40)) S (fun _ => y+8.20) (y+z) :=
    funext (centered_charge (left_pos _) hm.right_pos hs 8.20 y)
  obtain ⟨hj,hk⟩ := hh
  rw [he] at hj
  unfold penalty at hk
  rw [he,integral_add_left_eq_self] at hk
  constructor
  · have hx := hj.comp_sub_right y
    simpa only [add_sub_cancel] using hx
  have hR (k : ℝ) : moment (right (y+4.40)) (fun _ => 8.20) k 8.20 = Q ((y+4.40)/5) := by
    simp only [moment,sub_self,mul_zero,exp_zero,integral_const,smul_eq_mul,mul_one,right_mass]
  rw [hR] at hk
  have hf : π*8.20*phi 0/sin (π*(3/8))*exp (-((3/8)*(1-3/8)*8.20^2)/2) ≤ 0.004211 := by
    convert factor_exp using 2
    congr 1
    ring
  have hL : 0 ≤ moment (left (y+4.40)) (centered y S) K 0 :=
    integral_nonneg (fun _ => (exp_pos _).le)
  exact hk.trans_lt ((combine hL (Q_pos hm.xpos) (exp_pos _) hf hc).trans_lt
    (mul_lt_mul_of_pos_right hm.charge (Q_pos hm.xpos)))

#print axioms Prefix.interaction
end AppendixD.Force
