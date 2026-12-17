import EEndOdds

/-! The two later binary costs and the remaining target tail.
Each later edge admits the same simple estimate. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set
set_option maxHeartbeats 2200000

theorem farther {z : ℝ} (hl : 24 ≤ z) : 7.5 ≤ width z ∧ 7.7 ≤ N z-z := by
  have ha : 4 ≤ R 24 := by
    unfold R;rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)];norm_num
  have hb : 3.5 ≤ R (-24) := by
    unfold R;rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)];norm_num
  have hc : 3.7 ≤ R (-31) := by
    unfold R;rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)];norm_num
  have h₁ : R 24 ≤ R z := mono_R (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<24+6.8),abs_of_pos (by linarith : 0 < z+6.8)]
    linarith)
  have h₂ : R (-31) ≤ R (-N z) := mono_R (by
    have hn := after (by linarith : 13.78 ≤ z)
    rw [abs_of_neg (by norm_num : (-31:ℝ)+6.8<0),abs_of_neg (by linarith : -N z+6.8 < 0)]
    linarith)
  exact ⟨le_trans (b:=width 24) (by unfold width;linarith)
    (width_mono (by rw [abs_of_pos (by norm_num : (0:ℝ)<24)];exact hl)),by linarith [gap z]⟩

theorem separated {d : ℝ} (hd : 7.7 ≤ d) :
    d^2*(π/2)*exp (-d^2/4-0^2) ≤ 0.00004 := by
  have h₁ : d^2 ≤ 7.7^2*exp ((d^2-7.7^2)/4) := by
    linarith only [add_one_le_exp ((d^2-7.7^2)/4),pow_le_pow_left₀ (by norm_num) hd 2]
  have h₂ := mul_le_mul h₁ (show π/2 ≤ 1.571 by linarith [pi_lt_d4]) (by positivity) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
  rw [mul_right_comm (7.7^2) _ (1.571:ℝ),mul_assoc,←exp_add,
    show (d^2-7.7^2)/4 + (-d^2/4-0^2) = -14.8225 by ring]
  have h₃ : exp (-14.8225) ≤ 0.0000004 := by
    apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  linarith only [h₃]

theorem drop {q s : ℝ} (hq : 20.747 ≤ q) (hs : q+7.5 ≤ s) : γ s ≤ 0.00066*γ q := by
  have hh : (q^2-s^2)/50 ≤ -7.349 := by
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ q+7.5) hs 2,hq]
  have he : exp (-7.349) ≤ 0.00066 := by
    apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  rw [gamma_ratio q s,mul_comm]
  exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr hh).trans he) (AppendixD.Force.gamma_pos q).le

theorem small_edge {z q : ℝ} (hl : 24 ≤ z) (hq : 20.747 ≤ q) (hp : q ≤ left z) :
    B z ≤ 0.00019*γ q ∧ γ (right z) ≤ 0.00066*γ q := by
  have hw := farther hl
  have hs : q+7.5 ≤ right z := by linarith [length z,hw.1]
  have hv := drop hq hs
  have h₁ : M z ≤ 1.15*γ q := by
    have hh : tail (left z) ≤ tail q := by
      rw [tail_compl,tail_compl]
      linarith [stateLaw.strict.monotone hp]
    linarith only [mass_tail z,tail20 hq,hh,show 0 ≤ tail (right z) from measureReal_nonneg]
  have h₂ : M (N z) ≤ 1.15*(0.00066*γ q) := by
    linarith only [tail20 (by linarith : 20.747 ≤ right z),mass_next z,hv,
      show 0 ≤ tail (right (N z)) from measureReal_nonneg]
  have hb := Overlap.square_bound (z:=z) (h:=0) (by rw [zero_pow (by norm_num)];positivity) (by norm_num)
  have hg := AppendixD.Force.gamma_pos q
  refine ⟨le_of_sq_le_sq (hb.trans ?_) (by positivity),hv⟩
  rw [mul_assoc _ (M z)]
  have h₃ := mul_le_mul h₁ h₂ (m_pos _).le (by positivity)
  linarith only [mul_le_mul (separated hw.2) h₃ (mul_nonneg (m_pos _).le (m_pos _).le)
      (by norm_num),sq_nonneg (γ q)]

theorem later_edges {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    B (N z)+B (N (N z))+0.16691*tail (right (N (N (N z)))) ≤ 0.0004*γ (right z) := by
  let q := right z
  let y := N z
  have hq : 20.747 ≤ q := by unfold q right;linarith [(Term.radii hl hu).1]
  have hy : 24 ≤ y := by unfold y;linarith [(d17 hl hu).1]
  have hs : q ≤ left y := (step z).ge
  obtain ⟨h₁,h₂⟩ := small_edge hy hq hs
  have hs' : 20.747 ≤ right y := by linarith [ordered y]
  have hy' : 24 ≤ N y := by linarith [gap_lower y]
  obtain ⟨h₃,h₄⟩ := small_edge hy' hs' (step y).ge
  have h₅ : tail (right (N (N y))) ≤ 1.15*γ (right (N y)) := by
    have hh : 20.747 ≤ right (N y) := by
      have he := ordered (N y)
      rw [step] at he
      linarith
    linarith only [tail20 hh,mass_next (N y),m_pos (N (N y))]
  change B y+B (N y)+0.16691*tail (right (N (N y))) ≤ 0.0004*γ q
  linarith only [h₁,h₂,h₃,h₄,h₅,AppendixD.Force.gamma_pos q]

#print axioms later_edges
end AppendixE.End.Ref.Late
