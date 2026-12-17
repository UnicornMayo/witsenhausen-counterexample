import EEndMiddleLoss
import EEndMiddleOutside

/-! The complete terminal comparison reduces to six scalar inequalities
on [7.30,17]. No switch, gradient, coefficient integral, policy or
physical-edge quantifier occurs in these tests. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set
set_option maxHeartbeats 2800000
variable {z : ℝ}

/-- Estimate each later binary cost without a tilted correction. -/
def later (z : ℝ) :=
  √((gap z)^2*(π/2)*exp (-(gap z)^2/4)*M z*M (N z))

theorem later_bound (z : ℝ) : B z ≤ later z := by
  have hs := Overlap.square_bound (z:=z) (h:=0)
    (by rw [zero_pow (by decide : 2 ≠ 0)];exact sq_nonneg _) (by norm_num)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at hs
  exact le_sqrt_of_sq_le hs

theorem range (hl : 7.30 ≤ z) (hu : z < 17) :
    |z| ≤ 26 ∧ |N z| ≤ 26 ∧ tilt z^2 ≤ 1 ∧ 0 ≤ tilt (-z) ∧ tilt (-z) ≤ 1 := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];linarith
  have ht : N z-z ≤ 7.30 := by
    apply Log.hi (show z ∈ Icc (7.30:ℝ) 17 from ⟨hl,hu.le⟩)
    · linarith only [Log.rhi (z:=7.30) (t:=3.45) (by norm_num) (by norm_num),
        Log.rhi (z:=-7.30-7.30) (t:=3.32) (by norm_num) (by norm_num)]
    linarith only [Log.rhi (z:=17) (t:=3.748) (by norm_num) (by norm_num),
      Log.rhi (z:=-17-7.30) (t:=3.543) (by norm_num) (by norm_num)]
  have hy : |N z| ≤ 26 := by rw [abs_le];constructor <;> linarith [Log.low z]
  have hm : -L (-z) ≥ 0 := by
    have hh : 3.80 ≤ left z :=
      le_trans (by unfold left;linarith only [Log.rhi (z:=-7.30) (t:=3.3) (by norm_num) (by norm_num)])
        (left_strict.monotone hl)
    have he : right (-N (-z)) = left z := by rw [←step,reflected,neg_neg]
    have hq : 0 ≤ right (-N (-z)) := by linarith
    have hv := (width_mono hz).trans width26
    have hs := Log.support hq _ (Log.second _)
    rw [reflected,neg_neg,flip_log,he,show (width z-6.488)/6.488=
      (width z-6.488)*125/811 by ring] at hs
    have hh' : 4.05 ≤ left z :=
      le_trans (by unfold left;linarith only [Log.rhi (z:=-7.30) (t:=3.25) (by norm_num) (by norm_num)])
        (left_strict.monotone hl)
    linarith only [hs,hv,hh']
  refine ⟨hz,hy,?_,div_nonneg hm (gap_pos _).le,
    (center_range (by rwa [abs_neg]) (by linarith) (by linarith)).1⟩
  have hv : |tilt z| ≤ 1 := by
    rw [tilt,abs_div,abs_neg,abs_of_pos (gap_pos z),div_le_iff₀ (gap_pos z)]
    unfold gap
    linarith only [log_upper hl (by linarith),mul_le_mul_of_nonneg_left ht
      (show 0 ≤ N z-z by linarith [Log.low z])]
  simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2

def total (z : ℝ) :=
  keep (right z) (N z)+binary z+later (N z)+later (N (N z))+
    0.16691*tail (right (N (N (N z))))+error z-saving (N z)-saving2 (N z)

def net (z : ℝ) :=
  I z (right z)-total z-γ (right z)*(debit z)^2*100/23

structure Tests (z : ℝ) : Prop where
  second : slope2 z ≤ 0.022
  third : slope3 z ≤ 0.030
  moment_le : moment z ≤ 0.004
  move_right : -debit z ≤ test 0.00144 0.14 z (right z)+lower z-err (size z)
  move_left : test 0.0008 0.08 z (right z)+upper z+0.0003 ≤ debit z
  price : -1.46/1000000 ≤ net z

theorem begin_at (hl : 7.30 ≤ z) (hu : z < 17) (h : Tests z) :
    -total z+I z (right z) ≤ terminal z (εBound z (fee z)) (I z) (right z) := by
  obtain ⟨hz,hy,hs,_⟩ := range hl hu
  obtain ⟨_,ha,hb⟩ := outgoing hl hu hs
  have hh := actual_reference hl (by linarith) (εBound z (fee z))
  rw [at_reference]
  unfold total continuationBound at *
  linarith only [hh,E_le hz ha hb h.moment_le,saving2_le hy,binary_le hs,later_bound (N z),
    later_bound (N (N z))]

theorem end_at {x : ℝ} (hl : 7.30 ≤ z) (hu : z < 17) (h : Tests z)
    (hx : z+2.16 ≤ x) (hx' : x ≤ z+4.81) :
    -1.46/1000000 ≤ terminal z (εBound z (fee z)) (Price.exterior z) x := by
  obtain ⟨hz,_,hs,h₁,h₂⟩ := range hl hu
  obtain ⟨hl',hu'⟩ := incoming h₁ h₂
  have ha := (outgoing hl hu hs).2.1.trans h.second
  have hv := (u_le hz).trans h.moment_le
  have step' (y : ℝ) (hy : Window z y) : -1.46/1000000 ≤ terminal z (εBound z (fee z)) (I z) y := by
    have hh := motion hy ha hv (by linarith only [hl',h.move_right])
      (by linarith only [hu',h.move_left]) (εBound z (fee z))
    have hp := h.price
    unfold net at hp
    linarith only [hp,hh,begin_at hl hu h]
  rcases _root_.le_total x (stop z) with hx₁|hx₁
  · have hw : Window z x := ⟨hl,hu,hx,hx₁⟩
    have hh := step' x hw
    unfold terminal at *
    rwa [exterior_eq hw]
  exact (step' (stop z) ⟨hl,hu,by unfold stop;linarith,le_rfl⟩).trans
    (after_stop hl hu hx₁ hx' ha hv _)

theorem middle_of_tests (h : ∀ z, 7.30 ≤ z → z < 17 → Tests z) : MiddleEstimate := by
  intro e he hl hu
  obtain ⟨_,hp,hp',hx,hx'⟩ := final_switch he
  obtain ⟨hA,ha,hb⟩ := outgoing hl hu (range hl hu).2.2.1
  have hs := h _ hl hu
  have hδ := debit_le hl hu hp hp' hA ha hb hs.third hs.moment_le
  exact (end_at hl hu hs hx hx').trans (terminal_le he hl hδ le_rfl)

theorem terminal_estimate (h : ∀ z, 7.30 ≤ z → z < 17 → Tests z) : Price.EndEstimate :=
  endEstimate_iff.mpr (middle_of_tests h)

#print axioms terminal_estimate
end AppendixE.End.Ref.Mid
