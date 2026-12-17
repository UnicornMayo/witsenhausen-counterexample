import EEndMotion
import EGamma

/-! Mass coordinates of the actual initial state law. -/
noncomputable section
namespace AppendixE
open Real Set MeasureTheory AppendixD AppendixD.Force
set_option maxHeartbeats 1700000

def G (x : ℝ) := Bayes.source.real (Iic x)

theorem gammaCont : Continuous γ := by unfold γ gamma AppendixA.phi; fun_prop

theorem G_increment {a b : ℝ} (h : a ≤ b) :
    G b - G a = ∫ y in a..b, γ y := by
  have hs : Iic b \ Iic a = Ioc a b := by ext y; simp [and_comm]
  unfold G
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic,hs,
    intervalIntegral.integral_of_le h]
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
    gamma_int (s:=Ioc a b) measurableSet_Ioc (fun _ => (1:ℝ))

theorem G_all (a b : ℝ) : G b - G a = ∫ y in a..b, γ y := by
  rcases le_total a b with h|h
  · exact G_increment h
  rw [intervalIntegral.integral_symm,← G_increment h]
  ring

theorem stateLaw : End.Cdf G γ := by
  refine ⟨fun x => ?_,gammaCont,gamma_pos⟩
  have he : G = fun y => (∫ u in x..y, γ u) + G x := by
    ext y
    rw [← G_all,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (gammaCont.intervalIntegrable x x)
    gammaCont.stronglyMeasurable.stronglyMeasurableAtFilter gammaCont.continuousAt).add_const _

theorem G_bound {a b c : ℝ} (hab : a ≤ b)
    (ha : ∀ x ∈ Icc a b, γ x ≤ c) : G b - G a ≤ c*(b-a) := by
  rw [G_increment hab]
  have h := intervalIntegral.integral_mono_on hab (gammaCont.intervalIntegrable a b)
    (show IntervalIntegrable (fun _ => c) volume a b from intervalIntegrable_const) ha
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm c] using h

theorem distance_lower {x h c : ℝ} (hc : ∀ y ∈ uIcc h x, c ≤ γ y) :
    c*(x-h)^2/2 ≤ End.D γ x h := by
  let f (t : ℝ) := End.D γ t h - c*(t-h)^2/2
  have hd (t : ℝ) : HasDerivAt f ((t-h)*(γ t-c)) t := by
    exact ((stateLaw.diffD h t).sub ((((hasDerivAt_id' t).sub_const h).pow 2).const_mul c
      |>.div_const 2)).congr_deriv (by ring)
  have h0 : f h = 0 := by simp [f,End.D]
  suffices f h ≤ f x by rw [h0] at this; exact sub_nonneg.mp this
  rcases le_total h x with he|he
  · rw [uIcc_of_le he] at hc
    have hm : MonotoneOn f (Icc h x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y _ => (hd y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
      intro y hy
      have hb : y ∈ Icc h x := interior_subset hy
      rw [(hd y).deriv]
      exact mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr (hc y hb))
    exact hm (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he
  rw [uIcc_of_ge he] at hc
  have hm : AntitoneOn f (Icc x h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    intro y hy
    have hb : y ∈ Icc x h := interior_subset hy
    rw [(hd y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.2)
      (sub_nonneg.mpr (hc y hb))
  exact hm (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he

theorem distance_pos (x h : ℝ) : 0 ≤ End.D γ x h := by
  simpa using distance_lower (x:=x) (h:=h) (c:=0) (fun y _ => (gamma_pos y).le)

theorem distance_avg (x a b : ℝ) :
    End.D γ x ((a+b)/2) ≤ (End.D γ x a + End.D γ x b)/2 := by
  linarith only [stateLaw.addD a ((a+b)/2) x,stateLaw.addD b ((a+b)/2) x,
    distance_pos ((a+b)/2) a,distance_pos ((a+b)/2) b]

#print axioms stateLaw
#print axioms distance_avg
end AppendixE
