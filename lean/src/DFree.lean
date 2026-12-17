import AAction

/-! A degree-twenty Hermite square yields the additional curvature constant. -/
noncomputable section
namespace AppendixD
open MeasureTheory Real AppendixA AppendixA.Curvature
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
private def H20 (v : ℝ) := (654729075)*v^0 + (-6547290750)*v^1 + (9820936125)*v^2 + (-5237832600)*v^3 + (1309458150)*v^4 + (-174594420)*v^5 + (13226850)*v^6 + (-581400)*v^7 + (14535)*v^8 + (-190)*v^9 + (1)*v^10
private def L1 : List ℤ := [1127233558606517571932, -2221888184927608116364, 1998979700869423191364, -1457140616543373681364, 790129845015420328864, -309104767622167936864, 87270123968925316864, -17987052567741676864, 2742629939990359864, -312955589018491864, 26948548225818664, -1759287469158664, 87111792441664, -3256949515264, 90968373664, -1861614304, 27006604, -262204, 1524, -4]
private lemma test (y : ℝ) : (y^2+1)*poly L1 0 y =
    564474119626559497216*(-2*(y^2+1)+4)-4*(H20 (y^2))^2 := by
  norm_num [poly,L1,H20]
  ring
private lemma avg1 : avg L1 0 = 350440135757777274880 := by norm_num [avg,moment,L1]
private theorem point (u y : ℝ) :
    poly L1 0 y ≤ 564474119626559497216*((y^2-1)*u^2-4*y*u+2+2*u^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < y^2+1 by positivity)
  linarith only [test y,sq_nonneg ((y^2+1)*u-2*y),sq_nonneg (H20 (y^2))]

theorem curvature_two {g : ℝ → ℝ} (hg : Estimator g) (x : ℝ) :
    0.62 - 2*risk g x ≤ curve g x := by
  obtain ⟨hp,he⟩ := gaussian_poly L1 0
  have hr := (hg.int_risk x).const_mul 2
  have hi := hg.int_curve x
  have h : (∫ y, poly L1 0 y*phi y) ≤
      ∫ y, 564474119626559497216*(curveAt g x y + 2*riskAt g x y) := by
    apply integral_mono hp ((hi.add hr).const_mul _)
    intro y
    simp only [Pi.add_apply,curveAt,riskAt]
    linarith only [mul_le_mul_of_nonneg_right (point (err g x y) y) (phi_pos y).le]
  rw [he,avg1,integral_const_mul,integral_add hi hr,integral_const_mul] at h
  unfold risk curve
  linarith only [h]

open AppendixA.Free
private theorem numeric {T : ℝ} (hl : 0 ≤ T) (hu : T ≤ 0.5) :
    T*(1+T)*(1-T/2) + ((1-T+T^2)*exp T-1) ≤ (1+T)^2*(1-T/2)*T := by
  have h := exp_bound' hl (by linarith) (n:=4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hp : 0 ≤ 1-T+T^2 := by nlinarith
  have hq : 0 ≤ (1/2:ℝ)-T/6-85/96*T^2-11/96*T^3-5/96*T^4 := by
    linarith only [hu,pow_le_pow_left₀ hl hu 2,pow_le_pow_left₀ hl hu 3,pow_le_pow_left₀ hl hu 4]
  linarith only [mul_nonneg (sq_nonneg T) hq,mul_le_mul_of_nonneg_left h hp]

theorem free_half {t : ℝ} (h : t^2 ≤ 0.5) : free t ≤ t^2 := by
  have ht : t^2 < 2 := by linarith
  have hr := (floor_pos ht 0).1
  have hp : 0 < p t := by unfold p; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < p t^2*r t)
  unfold free
  rw [← integral_const_mul]
  apply (integral_mono ((free_integrable_sq ht).const_mul _) (major_eval t).1
    (fun y => (density t y ht).2)).trans
  rw [(major_eval t).2]
  exact numeric (sq_nonneg _) h
#print axioms curvature_two
#print axioms free_half
end AppendixD
