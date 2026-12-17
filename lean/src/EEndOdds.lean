import EEndOverlap
import EEndKeep
import EEndCredit

/-! Log odds and spacing bounds on the first edge of a continuation
from the far range. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set NormalTail
set_option maxHeartbeats 2400000

theorem p17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) : 13.646+0.97*(z-17) ≤ left z := by
  have ht : R (-17) ≤ 3.354 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have hv : R (-26) ≤ 3.624 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  unfold left
  rcases hl.eq_or_lt with h|h
  · subst z;linarith
  rcases hu.eq_or_lt with h'|h'
  · subst z;linarith
  have hh := AppendixE.Ref.Rweak (-17) (-26) (show 0 < (26-z)/9 by linarith)
    (show 0 < (z-17)/9 by linarith) (by ring)
  rw [show (26-z)/9*(-17)+(z-17)/9*(-26) = -z by ring] at hh
  simp_rw [←radius_eq] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht (show 0 ≤ 26-z by linarith),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ z-17 by linarith)]

theorem width17 : 7.10 ≤ width 17 := by
  have hh : 3.353 ≤ R (-17) := by
    unfold R;rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)];norm_num
  unfold width
  linarith [(Term.radii (z:=17) le_rfl (by norm_num)).1]

theorem d17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    7.287+0.067*(z-17) ≤ N z-z ∧ N z-z ≤ 7.29+0.08*(z-17) := by
  have h₁ : 3.747+0.035*(z-17) ≤ R z := by
    unfold R
    rw [←sub_le_iff_le_add']
    apply le_sqrt_of_sq_le
    linarith only [hl,sq_nonneg (z-17)]
  have h₂ : 3.54+0.032*(z-17) ≤ R (-(z+(7.287+0.067*(z-17)))) := by
    unfold R
    rw [←sub_le_iff_le_add']
    apply le_sqrt_of_sq_le
    linarith only [hl,sq_nonneg (z-17)]
  constructor
  · rw [le_sub_iff_add_le',←left_strict.le_iff_le,step]
    unfold left right
    linarith only [h₁,h₂]
  have hh := gap_cap hl hu
  unfold right at hh
  linarith only [hh,(Term.radii hl hu).2]

def E₀ (z : ℝ) := (right z^2-left z^2)/50

theorem exponent17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    4.88+0.27*(z-17) ≤ E₀ z ∧ E₀ z ≤ 4.886+0.36*(z-17) := by
  have hp := p17 hl hu
  have hq : 20.747+(z-17) ≤ right z := by unfold right; linarith [(Term.radii hl hu).1]
  have hq' : right z ≤ 20.7475+1.038*(z-17) := by unfold right;linarith [radius_upper hl hu]
  have hw : 7.10 ≤ right z-left z := by
    rw [length]
    exact width17.trans (width_mono (by rw [abs_of_pos (by norm_num : (0:ℝ) < 17)];exact hl))
  unfold E₀
  constructor
  · have hs := mul_le_mul_of_nonneg_right hw (show 0 ≤ right z+left z by linarith)
    linarith only [hs,hp,hq,hl]
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ right z) hq' 2,
    pow_le_pow_left₀ (by linarith : 0 ≤ 13.646+0.97*(z-17)) hp 2,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]

theorem ratio17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    0.69*(N z-z) ≤ L z := by
  let p := left z
  let q := right z
  have hp : 13.646 ≤ p := by unfold p;linarith [p17 hl hu]
  have hp' : p ≤ 23 := by unfold p left;linarith [floor (-z)]
  have hw : 7.10 ≤ q-p := by
    unfold p q
    rw [length]
    exact width17.trans (width_mono (by rw [abs_of_pos (by norm_num : (0:ℝ) < 17)];exact hl))
  have hq : 0 < q := by linarith
  have h₁ : 0.69*(N z-z) ≤ E₀ z+0.16 := by
    linarith only [(d17 hl hu).2,(exponent17 hl hu).1,hl]
  have h₂ : 1+exp (0.69*(N z-z)) ≤ 1.20*exp (E₀ z) := by
    have he : exp 0.16 ≤ 1.18 := by
      apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
    have he' : 50 ≤ exp (E₀ z) := by
      apply le_trans (b:=exp 1^4)
      · exact le_trans (b:=(2.7:ℝ)^4) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4)
      rw [←exp_nat_mul,exp_le_exp]
      push_cast
      linarith [(exponent17 hl hu).1]
    have hs := exp_le_exp.mpr h₁
    rw [exp_add] at hs
    linarith only [hs,he',mul_le_mul_of_nonneg_left he (exp_pos (E₀ z)).le]
  have h₃ : 1.20*(1+(p/5)^2) ≤ p/5*(q/5) := by
    linarith only [mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ p),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp'),hp,hp']
  have h₄ : φ (p/5) = exp (E₀ z)*φ (q/5) := by
    unfold φ
    rw [mul_left_comm,←exp_add,E₀]
    unfold p q
    ring_nf
  have h₅ : 1.20*exp (E₀ z)*tail q ≤ tail p := by
    rw [tail_eq,tail_eq]
    apply le_trans _ (mills (p/5))
    rw [le_div_iff₀ (by positivity),h₄]
    have hQ := AppendixD.Force.Q_pos (show 0 < q/5 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg (exp_pos (E₀ z)).le hQ.le),
      mul_le_mul_of_nonneg_left (mills_upper (q/5))
        (mul_nonneg (show 0 ≤ p/5 by linarith) (exp_pos (E₀ z)).le)]
  have h₆ : (1+exp (0.69*(N z-z)))*tail q ≤ tail p :=
    (mul_le_mul_of_nonneg_right h₂ measureReal_nonneg).trans h₅
  have h₇ : M (N z) ≤ tail q := by
    unfold q
    linarith only [mass_next z,show 0 ≤ tail (right (N z)) from measureReal_nonneg]
  rw [L,le_log_iff_exp_le (div_pos (m_pos _) (m_pos _)),le_div_iff₀ (m_pos _)]
  unfold p q at h₆
  unfold q at h₇
  linarith only [mass_tail z,h₆,mul_le_mul_of_nonneg_left h₇ (exp_pos (0.69*(N z-z))).le]

#print axioms ratio17
end AppendixE.End.Ref.Late

namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set NormalTail
set_option maxHeartbeats 2500000

theorem tail_upper {q A : ℝ} (hq : 0 ≤ q) (h : 5*Cubic.D (q/5) ≤ A*Cubic.C (q/5)) :
    tail q ≤ A*γ q := by
  rw [tail_eq]
  unfold γ AppendixD.Force.gamma
  rw [AppendixD.Switch.phi_eq]
  apply le_of_mul_le_mul_left _ (show 0 < Cubic.C (q/5) by unfold Cubic.C;positivity)
  linarith only [Cubic.upper (q/5),mul_le_mul_of_nonneg_right h (phi_pos (q/5)).le]

theorem tail13 {q : ℝ} (hq : 13.646 ≤ q) : tail q ≤ 1.65*γ q := by
  apply tail_upper (by linarith)
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hq
  unfold Cubic.C Cubic.D
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem tail20 {q : ℝ} (hq : 20.747 ≤ q) : tail q ≤ 1.15*γ q := by
  apply tail_upper (by linarith)
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hq
  unfold Cubic.C Cubic.D
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem product17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    M z * M (N z) ≤ 1.65*1.15*exp (E₀ z)*(γ (right z))^2 := by
  have h₁ : M z ≤ 1.65*γ (left z) := by
    linarith only [mass_tail z,tail13 (show 13.646 ≤ left z by linarith [p17 hl hu]),
      show 0 ≤ tail (right z) from measureReal_nonneg]
  have h₂ : M (N z) ≤ 1.15*γ (right z) := by
    have hq : 20.747 ≤ right z := by unfold right;linarith [(Term.radii hl hu).1]
    linarith only [mass_next z,tail20 hq,show 0 ≤ tail (right (N z)) from measureReal_nonneg]
  apply (mul_le_mul h₁ h₂ (m_pos _).le ((m_pos _).le.trans h₁)).trans_eq
  rw [gamma_ratio (right z) (left z),E₀]
  ring

theorem growth {τ d E : ℝ} (ht : 0 ≤ τ)
    (hd : 7.287+0.067*τ ≤ d) (hu : d ≤ 7.29+0.08*τ) (he : E ≤ 4.886+0.36*τ) :
    d^2*(π/2)*exp (-d^2/4-0.69^2)*(1.65*1.15*exp E) ≤ (0.150*exp (0.083*τ))^2 := by
  have hp : d ≤ 7.29*exp (0.011*τ) := by linarith only [hu,ht,add_one_le_exp (0.011*τ)]
  have h₁ : 2*(0.011*τ)+(-d^2/4-0.69^2)+E ≤
      2*(-4.43259)+2*(0.083*τ) := by
    linarith only [he,ht,pow_le_pow_left₀ (by linarith : 0 ≤ 7.287+0.067*τ) hd 2,sq_nonneg τ]
  have h₂ : exp (-4.43259) ≤ 0.01191 := by
    apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ d) hp 2)
    (show π/2 ≤ 1.571 by linarith [pi_lt_d4]) (by positivity) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le) (by positivity : 0 ≤ 1.65*1.15*exp E))
  have hh := exp_le_exp.mpr h₁
  have exp_two_mul (x : ℝ) : exp (2*x) = (exp x)^2 := by rw [two_mul,exp_add,sq]
  rw [exp_add,exp_add,exp_add,exp_two_mul,exp_two_mul,exp_two_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h₂ 2)
    (sq_nonneg (exp (0.083*τ))),sq_nonneg (exp (0.083*τ))]

theorem B17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    B z ≤ γ (right z)*(0.150*exp (0.083*(z-17))) := by
  have hd : 0 < N z-z := by linarith [gap_lower z]
  have hh : 0.69 ≤ L z/(N z-z) := (le_div_iff₀ hd).mpr (ratio17 hl hu)
  have hs := Overlap.square_bound (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.69) hh 2)
    (by norm_num)
  have ht := growth (by linarith : 0 ≤ z-17) (d17 hl hu).1 (d17 hl hu).2 (exponent17 hl hu).2
  have hp := AppendixD.Force.gamma_pos (right z)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_assoc _ (M z)] at hs
  apply hs.trans
  apply le_trans (mul_le_mul_of_nonneg_left (product17 hl hu) (by positivity))
  rw [←mul_assoc _ _ (γ (right z)^2),mul_pow,mul_comm (γ (right z)^2)]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

#print axioms B17
end AppendixE.End.Ref.Late
