import EOddsKappa

/-! The actual Gaussian overlap curvature and the scale at the lower
endpoint of the spacing interval. -/
noncomputable section
namespace AppendixE.Odds
open Real Set MeasureTheory AppendixA AppendixD Rank Rank.Overlap
set_option maxHeartbeats 2200000
variable {d d₀ m n L : ℝ}

theorem massK_eq (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    massK d m n = 2*d*relative m n*phi (d/2) * (∫ t, core d (log (m/n)) t) := by
  let L := log (m/n)
  let f := fun t => core d L (t-L)
  have hi : (∫ y, core d L (d*(y-d/2)-L)) =
      d⁻¹ * (∫ t, core d L t) := by
    change (∫ y, f (d*(y-d/2))) = _
    rw [integral_sub_right_eq_self (fun z => f (d*z)) (d/2),
      Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hd),smul_eq_mul]
    unfold f
    rw [integral_sub_right_eq_self]
  unfold massK kappa
  simp_rw [fun x => identity hm hn x (d*(x-d/2)-log (m/n)) rfl hd]
  rw [integral_const_mul,hi]
  unfold L
  field_simp

theorem massK_le (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (hl : |log (m/n)| ≤ d) :
    massK d m n ≤ relative m n * cap d (log (m/n)) := by
  rw [massK_eq hd hm hn]
  have hp := relative_pos hm n
  have hv := phi_pos (d/2)
  apply (mul_le_mul_of_nonneg_left (core_bound hd hl) (by positivity)).trans_eq
  unfold cap
  ring

def sigma (d₀ d L : ℝ) := √(scaledK d L / scaledK d₀ L)

theorem sigma_pos (hd : 0 < d) (h₀ : 0 < d₀) (L : ℝ) : 0 < sigma d₀ d L := by
  rw [sigma,scaledK_eq hd,scaledK_eq h₀]
  have := cap_pos hd L
  have := cap_pos h₀ L
  positivity

theorem sigma_eq (hd : 0 < d) (h₀ : 0 < d₀) (L : ℝ) :
    cap d L = cap d₀ L * sigma d₀ d L ^ 2 := by
  have ha := cap_pos hd L
  have hb := cap_pos h₀ L
  rw [sigma,scaledK_eq hd,scaledK_eq h₀,sq_sqrt (by positivity)]
  field_simp

theorem sigma_symm (hd : 0 < d) (h₀ : 0 < d₀) (L : ℝ) :
    sigma d₀ d (-L) = sigma d₀ d L := by
  unfold sigma
  rw [scaledK_eq hd,scaledK_eq h₀,scaledK_eq hd,scaledK_eq h₀,
    mul_div_mul_right _ _ (exp_pos _).ne',mul_div_mul_right _ _ (exp_pos _).ne']
  unfold cap
  rw [neg_sq]

theorem massK_scaled (hd : 0 < d) (h₀ : 0 < d₀) (hm : 0 < m) (hn : 0 < n)
    (hl : |log (m/n)| ≤ d) :
    massK d m n ≤ relative m n * (cap d₀ (log (m/n)) * sigma d₀ d (log (m/n))^2) := by
  rw [←sigma_eq hd h₀]
  exact massK_le hd hm hn hl

#print axioms massK_scaled
end AppendixE.Odds
