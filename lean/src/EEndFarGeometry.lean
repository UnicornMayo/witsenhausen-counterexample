import EEndIncomingRange
import EEndOdds

/-! Bounds at the incoming edge of a far group. A single affine
estimate of the overlap center controls the atomic coefficient. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set
set_option maxHeartbeats 2200000

theorem r_in {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    3.3536+0.020*(z-17) ≤ R (-z) ∧ R (-z) ≤ 3.354+0.027*(z-17) := by
  unfold R
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  constructor
  · rw [←sub_le_iff_le_add']
    apply le_sqrt_of_sq_le
    linarith only [hl,sq_nonneg (z-17)]
  rw [←le_sub_iff_add_le',sqrt_le_left (by linarith)]
  linarith only [hp,hl]

theorem r_in' {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    3.5235+0.028*(z-17) ≤ R (z-(6.877+0.048*(z-17))) ∧
    R (z-(6.877+0.048*(z-17))) ≤ 3.5236+0.032*(z-17) ∧
    R (-(z-(6.877+0.048*(z-17)))) ≤ 3.2563+0.016*(z-17) := by
  unfold R
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  refine ⟨?_,?_,?_⟩
  · rw [←sub_le_iff_le_add']
    apply le_sqrt_of_sq_le
    linarith only [hl,sq_nonneg (z-17)]
  · rw [←le_sub_iff_add_le',sqrt_le_left (by linarith)]
    linarith only [hp,hl]
  rw [←le_sub_iff_add_le',sqrt_le_left (by linarith)]
  linarith only [hp,hl]

theorem gap_in {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    6.877+0.048*(z-17) ≤ N (-z)- -z ∧ N (-z)- -z ≤ 6.878+0.059*(z-17) ∧
    width (-N (-z)) ≤ 6.78+0.048*(z-17) := by
  obtain ⟨h₁,h₂⟩ := r_in hl hu
  obtain ⟨h₃,h₄,h₅⟩ := r_in' hl hu
  have hd : 6.877+0.048*(z-17) ≤ N (-z)- -z := by
    apply Log.bottom
    rw [neg_neg]
    linarith only [h₁,h₃]
  have hp : 0 ≤ -N (-z) := by linarith [incoming_gaps (z:=-z) (by linarith) (by linarith)]
  have hh : R (-N (-z)) ≤ R (z-(6.877+0.048*(z-17))) := mono_R (by
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith)
  have hw := width_mono (x:=-N (-z)) (y:=z-(6.877+0.048*(z-17)))
    (by rw [abs_of_nonneg hp];linarith)
  have ht := step (-z)
  unfold right left at ht
  unfold width at *
  exact ⟨hd,by linarith,by linarith⟩

theorem odds_in {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    0.33*(N (-z)- -z) ≤ -L (-z) ∧ -L (-z) ≤ 3.705+0.31*(z-17) := by
  obtain ⟨hd,hd',hw⟩ := gap_in hl hu
  have h₁ : left z ≤ 13.647+0.98*(z-17) := by unfold left;linarith [(r_in hl hu).1]
  have h₂ : 13.646+0.97*(z-17) ≤ left z := p17 hl hu
  have he : right (-N (-z)) = left z := by rw [←step,reflected,neg_neg]
  have hp : 0 ≤ right (-N (-z)) := by linarith
  have hv := Log.support hp _ (Log.second _)
  have ht := center_mass_le hp
  rw [reflected,neg_neg,flip_log,he] at hv
  rw [show (width z-6.488)/6.488=(width z-6.488)*125/811 by ring] at hv
  rw [flip_log,he] at ht
  have hh : width z ≤ 7.70 :=
    (width_mono (by rwa [abs_of_nonneg (by linarith)] : |z| ≤ 26)).trans width26
  have hs := mul_le_mul h₁ hw (by linarith [width_bound (-N (-z))]) (by linarith)
  exact ⟨by linarith only [hd',hh,hv,h₂,hl],
    by linarith only [ht,hs,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]⟩

theorem center_in {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    let d := N (-z)- -z
    let s := -L (-z)/d
    let x := d/2-s
    0.33 ≤ s ∧ s ≤ 1 ∧ 2.8997-0.0175*(z-17) ≤ x ∧ d-x ≤ 3.979+0.077*(z-17) := by
  obtain ⟨h₁,h₂,_⟩ := gap_in hl hu
  obtain ⟨h₃,h₄⟩ := odds_in hl hu
  have hp : 0 < N (-z)- -z := by linarith
  have hs : -L (-z)/(N (-z)- -z) ≤ 0.5388+0.0415*(z-17) := by
    rw [div_le_iff₀ hp]
    have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 0.5388+0.0415*(z-17) by linarith)
    linarith only [h₄,hh,sq_nonneg (z-17),hl]
  exact ⟨(le_div_iff₀ hp).mpr h₃,by linarith,by linarith,by linarith⟩

#print axioms center_in
end AppendixE.End.Ref.Late
