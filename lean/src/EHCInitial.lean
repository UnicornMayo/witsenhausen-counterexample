import EHCMills

/-! Two initial one-sided terms without subtracting a nearly unit
normal distribution value. This avoids any division by a small tail. -/
noncomputable section
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open Real MeasureTheory Set AppendixA Thermal
variable {x : ℝ} {a : R} {d L s : ℝ}

theorem ratio_hit (ha : Hit a x) (hx : 1 ≤ x) (i j : ℕ) :
    Hit (millsAux a i j) (ratio x j) := by
  have hp (k : ℕ) : 1 ≤ x+ratio x k := hx.trans (le_add_of_nonneg_right (ratio_pos hx k).le)
  induction i generalizing j with
  | zero =>
    refine ⟨?_,?_⟩
    · change val 0 ≤ ratio x j
      simp only [val,Int.cast_zero,zero_div]
      exact (ratio_pos hx j).le
    change ratio x j ≤ val (R.z (j+1)).hi
    refine le_trans ?_ (whole (j+1)).2
    rw [ratio_eq hx]
    push_cast
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by linarith only [hp (j+1)])).mpr (hp _))
  | succ i ih =>
    rw [millsAux,ratio_eq hx]
    simpa only [Nat.cast_add,Nat.cast_one] using
      (whole (j+1)).mul ((ha.add (ih (j+1))).inv (hp _))

theorem mills_hit (ha : Hit a x) (hx : 1 ≤ x) :
    Hit (mills a) (1/(x+ratio x 0)) :=
  (ha.add (ratio_hit ha hx 144 0)).inv (hx.trans (le_add_of_nonneg_right (ratio_pos hx _).le))

theorem mills_eq (hx : 1 ≤ x) :
    (∫ t in Ioi x, phi t) = phi x*(1/(x+ratio x 0)) := by
  have h₀ : Q x 0 = ∫ t in Ioi x, phi t := by
    simpa [Q,q] using scaled_tail (by norm_num : (0:ℝ)<1) x phi
  rw [←h₀,ratio]
  have h₁ := Q_pos hx 0
  have h₂ := Q_pos hx 1
  have h₃ : 0 < x := by linarith
  field_simp
  linarith only [Q_first hx]

theorem shift_phi (hd : 0 < d) (hs : s^2=1) (L : ℝ) :
    exp (d^2/8+s*L/2) * phi (d/2+s*(L/d)) = phi (L/d) := by
  rw [phi,phi,←mul_div_assoc,←exp_add]
  congr 2
  field_simp
  ring_nf
  rw [hs]
  ring

theorem V_mills (hd : 0 < d) (hs : s^2=1) (hx : 1 ≤ d/2+s*(L/d)) :
    V d L s 0 = d*phi (L/d)*(1/((d/2+s*(L/d))+ratio (d/2+s*(L/d)) 0)) := by
  rw [flank_zero hd hs,mills_eq hx,←shift_phi hd hs L]
  ring

#print axioms V_mills
#print axioms mills_hit
end AppendixE.Series.Numeric
