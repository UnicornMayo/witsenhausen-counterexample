import EEndEdges
import EEndStiffness

/-! Combining the far switch estimate, binary charges and continuation
control savings. Only pointwise incoming and outgoing coefficient bounds
and a second moment bound occur as assumptions. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set
set_option maxHeartbeats 2400000

structure Outgoing (z : ℝ) : Prop where
  atomic : A z ≤ 0.00041
  second : alpha z ≤ 0.0027
  third : beta z ≤ 0.0038
  moment : u z ≤ 0.0031

structure Incoming (z : ℝ) : Prop where
  atomic : A (-z) ≤ 0.075+0.011*(z-17)
  second : alpha (-z) ≤ 0.72
  third : beta (-z) ≤ 0.68
  relative : beta (-z) ≤ 5.5*A (-z)

theorem initial {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) (h : Outgoing z) :
    γ (right z)*(0.0781-0.031*(z-17)-0.150*exp (0.083*(z-17))-
      0.0027*exp (0.40*(z-17))) ≤ terminal z (εBound z 0.0005) (lateI z) (right z) := by
  have hl' : 7.30 ≤ z := by linarith
  have hu' : z ≤ 35 := by linarith
  have hs := saves (by linarith [gap_lower z] : 7.30 ≤ N z) (top₂ hu')
  have hp : 0 ≤ P (N z) := integral_nonneg fun _ => sq_nonneg _
  have ht := mul_nonneg (show 0 ≤ stiffness (N z)-0.012 by linarith [(coeff_full hl' hu').1]) hp
  have hv := actual_reference hl' hu (εBound z 0.0005)
  unfold continuationBound at hv
  rw [at_reference]
  linarith only [hs,ht,hv,E17 hl hu h.atomic h.second h.third h.moment,
    credit17 hl hu,B17 hl hu,later_edges hl hu,keep17 hl hu]

theorem center17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    0.08*z ≤ z-b z ∧ z-b z ≤ 2.91 := by
  have hc := Shape.centered (z:=z) (by rw [abs_of_nonneg (by linarith)];exact hu)
  have hn := hc.near
  rw [min_eq_left (by linarith)] at hn
  exact ⟨hn,(abs_le.mp hc.size).2⟩

theorem k17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) (h : Outgoing z) (i : Incoming z) :
    0.022 ≤ k z ∧ k z ≤ 0.036 := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];exact hu
  refine ⟨?_,(abs_le.mp (k_bound hz)).2⟩
  rw [k,le_div_iff₀ (by linarith [stiffness26 hz])]
  unfold stiffness
  linarith only [h.second,i.second]

theorem slope17 {z y : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) (h : Outgoing z) (i : Incoming z)
    (hy : z+2.16 ≤ y) (hy' : y ≤ z+4.81) :
    Term.low (R z) (y-z) ≤ slopeJ z (iLate z) y ∧
    slopeJ z (iLate z) y ≤ Term.high (z-17) (R z) (y-z) := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];exact hu
  obtain ⟨h₁,h₂⟩ := center17 hl hu
  obtain ⟨h₃,h₄⟩ := k17 hl hu h i
  have hp : 0 ≤ y-b z := by linarith
  have hk : stiffness z*k z = 0.04 := mul_div_cancel₀ _ (by linarith [stiffness26 hz])
  have he : stiffness z*(v z y)^2 = 0.04*k z*(y-b z)^2 := by
    unfold v
    rw [mul_pow,pow_two (k z),←mul_assoc,←mul_assoc,hk]
  have hlo : 0.00088*(y-z+0.08*z)^2 ≤ stiffness z*(v z y)^2 := by
    rw [he]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (sq_nonneg _) (by linarith)
  have hhi : stiffness z*(v z y)^2 ≤ 0.00144*(y-z+2.91)^2 := by
    rw [he]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hp (by linarith) 2) (sq_nonneg _) (by norm_num)
  have hv : 0.077 ≤ v z y :=
    le_trans (by norm_num : (0.077:ℝ) ≤ 0.022*3.52)
      (mul_le_mul h₃ (by linarith) (by norm_num) (by linarith))
  have hv' : v z y ≤ 0.278 :=
    (mul_le_mul h₄ (by linarith : y-b z ≤ 7.72) hp (by norm_num)).trans (by norm_num)
  obtain ⟨h₅,h₆⟩ := lastP_late (nominal_signs hz).1 h.second
    (nominal_signs (z:=-z) (by rwa [abs_neg])).2 i.third i.relative
    (u_pos z) h.moment (by linarith) hv'
    (by linarith only [pow_le_pow_left₀ (by norm_num) hv 2,h.moment])
  obtain ⟨h₇,h₈⟩ := late_I_slope hl hy hy'
  unfold Term.low Term.high slopeJ right
  exact ⟨by linarith only [hhi,h₅,h₇],by linarith only [hlo,h₆,h₈,i.atomic]⟩

theorem terminal17 {z x : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) (h : Outgoing z) (i : Incoming z)
    (hx : z+2.16 ≤ x) (hx' : x ≤ z+4.81) :
    -0.00000146 ≤ terminal z (εBound z 0.0005) (lateI z) x := by
  refine Term.after17 (j:=slopeJ z (iLate z)) hl hu hx
    (fun y _ => terminal_deriv _ _ (late_deriv z y)) ?_ (initial hl hu h)
  intro y hy
  obtain ⟨h₁,h₂⟩ := Term.radii hl hu
  have hy₁ := le_trans (le_min (by unfold right;linarith) hx) hy.1
  have hy₂ := le_trans hy.2 (max_le (by unfold right;linarith) hx')
  obtain ⟨hs,ht⟩ := slope17 hl hu h i hy₁ hy₂
  exact ⟨fun _ => hs,fun _ => ht⟩

#print axioms initial
#print axioms terminal17
end AppendixE.End.Ref.Late
