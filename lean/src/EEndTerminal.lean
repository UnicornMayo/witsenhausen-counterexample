import ESigned
import EEndReference
import AFinishExp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Signed switch estimates from the two one-sided derivative supports.
For z ≥ 17 a single rational estimate for the signed debit avoids the
separate triangular exponential estimate after changing the switch. -/
noncomputable section
namespace AppendixE.End.Term
open MeasureTheory Real Set
set_option maxHeartbeats 1800000

theorem signed_move {J j : ℝ → ℝ} {g κ q x : ℝ} (hκ : 0 < κ) (hc : 0 < κ-q*g/75)
    (hd : ∀ y ∈ uIcc q x, HasDerivAt J (j y*γ y) y)
    (hb : ∀ y ∈ uIcc q x, 0 ≤ (x-q)*(j y-(g+κ*(y-q)))) :
    J q - charge q g κ ≤ J x := by
  have hs := signed_debit hκ hc (show x ∈ Icc x x from ⟨le_rfl,le_rfl⟩)
  have hl := mul_nonneg hκ.le (distance_pos x (proj x x q g κ))
  let F (y : ℝ) := J y-gain q g κ y
  have d (y : ℝ) (hy : y ∈ uIcc q x) :
      HasDerivAt F ((j y-(g+κ*(y-q)))*γ y) y := by
    refine ((hd y hy).sub ((((stateLaw.derivative y).sub_const (G q)).const_mul g).add
      ((stateLaw.diffD q y).const_mul κ))).congr_deriv ?_
    ring
  have hg : gain q g κ q = 0 := by simp [gain,D]
  suffices F q ≤ F x by unfold F at this; linarith only [hs,hl,this,hg]
  rcases lt_trichotomy q x with he|he|he
  · rw [uIcc_of_le he.le] at d hb
    have hm : MonotoneOn F (Icc q x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y hy => (d y hy).continuousAt.continuousWithinAt
      · exact fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt
      intro y hy
      have hy' : y ∈ Icc q x := interior_subset hy
      rw [(d y hy').deriv]
      exact mul_nonneg (nonneg_of_mul_nonneg_right (hb y hy') (sub_pos.mpr he))
        (AppendixD.Force.gamma_pos _).le
    exact hm (left_mem_Icc.mpr he.le) (right_mem_Icc.mpr he.le) he.le
  · rw [he]
  rw [uIcc_of_ge he.le] at d hb
  have hm : AntitoneOn F (Icc x q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y hy => (d y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hy' : y ∈ Icc x q := interior_subset hy
    rw [(d y hy').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonneg_right (hb y hy') (sub_neg.mpr he))
      (AppendixD.Force.gamma_pos _).le
  exact hm (left_mem_Icc.mpr he.le) (right_mem_Icc.mpr he.le) he.le

def B (τ : ℝ) := 0.11+0.031*τ

theorem charge_bound {τ q : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 9) (hq : q ≤ 30.1) :
    0 < 0.30-q*B τ/75 ∧ charge q (B τ) 0.30 ≤ γ q*(0.024*exp (0.69*τ)) := by
  have hb : 0 ≤ B τ := by unfold B;positivity
  have hb' : B τ ≤ 0.11*exp (0.282*τ) := by
    unfold B;linarith only [ht,add_one_le_exp (0.282*τ)]
  have h₁ := mul_le_mul_of_nonneg_right hq hb
  have hp : 0 < 0.30-q*B τ/75 := by unfold B at *;linarith only [hu,h₁]
  have h₂ : 0.11^2 ≤ 0.024*(1+0.126*τ)*(2*(0.30-q*B τ/75)) := by
    have hs := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+0.126*τ by positivity)
    unfold B at *
    linarith only [hs,mul_nonneg ht (sub_nonneg.mpr hu),ht]
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp (0.126*τ)) hp.le
  have h₄ : 0.11^2 ≤ 0.024*exp (0.126*τ)*(2*(0.30-q*B τ/75)) := by
    linarith only [h₂,h₃]
  refine ⟨hp,?_⟩
  rw [charge,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (AppendixD.Force.gamma_pos q).le
  apply le_trans (pow_le_pow_left₀ hb hb' 2)
  rw [mul_pow,← exp_nat_mul,show 0.69*τ = 0.126*τ+(↑(2:ℕ):ℝ)*(0.282*τ) by norm_num;ring,
    exp_add]
  linarith only [mul_le_mul_of_nonneg_right h₄ (exp_pos ((↑(2:ℕ):ℝ)*(0.282*τ))).le]

theorem outward {τ q : ℝ} (ht : 0 ≤ τ) (hq : 0 ≤ q) :
    0 < 0.35-q*(-0.071)/75 ∧ charge q (-0.071) 0.35 ≤ γ q*(0.024*exp (0.69*τ)) := by
  have hp : 0 < 0.35-q*(-0.071)/75 := by linarith
  refine ⟨hp,?_⟩
  rw [charge,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (AppendixD.Force.gamma_pos q).le
  have hs := one_le_exp_iff.mpr (show 0 ≤ 0.69*τ by positivity)
  linarith only [mul_le_mul_of_nonneg_right hs hp.le,hq]

theorem switch_motion {J j : ℝ → ℝ} {q x τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 9)
    (hl : 0 ≤ q) (hh : q ≤ 30.1)
    (hd : ∀ y ∈ uIcc q x, HasDerivAt J (j y*γ y) y)
    (hj : ∀ y ∈ uIcc q x, (q ≤ y → -0.071+0.35*(y-q) ≤ j y) ∧
      (y ≤ q → j y ≤ B τ-0.30*(q-y))) :
    J q - γ q*(0.024*exp (0.69*τ)) ≤ J x := by
  rcases le_total q x with hx|hx
  · obtain ⟨h₁,h₂⟩ := outward ht hl
    refine le_trans (sub_le_sub_left h₂ _) (signed_move (by norm_num) h₁ hd ?_)
    intro y hy
    have hy' := hy
    rw [uIcc_of_le hx] at hy'
    exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ((hj y hy).1 hy'.1))
  obtain ⟨h₁,h₂⟩ := charge_bound ht hu hh
  refine le_trans (sub_le_sub_left h₂ _) (signed_move (by norm_num) h₁ hd ?_)
  intro y hy
  have hy' := hy
  rw [uIcc_of_ge hx] at hy'
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
    (by linarith only [(hj y hy).2 hy'.2])

theorem exterior_surplus {τ : ℝ} (ht : 0 ≤ τ) :
    0 < 0.0781-0.031*τ-0.150*exp (0.083*τ)-0.0027*exp (0.40*τ)-
        0.024*exp (0.69*τ)+0.1002*exp (0.82*τ) := by
  have chord (t : ℝ) (h : 0 ≤ t) (hu : t ≤ 0.82) :
      0.82*exp (t*τ) ≤ 0.82-t+t*exp (0.82*τ) := by
    have hh := convexOn_exp.2 (mem_univ 0) (mem_univ (0.82*τ))
      (show 0 ≤ (0.82-t)*50/41 by linarith) (show 0 ≤ t*50/41 by positivity)
      (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_zero,
      show (0.82-t)*50/41*0+t*50/41*(0.82*τ) = t*τ by ring] at hh
    linarith only [hh]
  linarith only [chord 0.083 (by norm_num) (by norm_num),chord 0.40 (by norm_num) (by norm_num),
    chord 0.69 (by norm_num) (by norm_num),ht,add_one_le_exp (0.82*τ)]

theorem target {τ q : ℝ} (ht : 0 ≤ τ) (hq : 20.747+τ ≤ q) :
    γ q*(0.1002*exp (0.82*τ)) ≤ 0.00000146 := by
  have h₁ : γ 0 ≤ 0.07979 := by
    have hb : 2.50658 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [pi_gt_d4])
    unfold γ AppendixD.Force.gamma AppendixA.phi
    rw [zero_div,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,
      div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    linarith only [hb]
  have h₂ : exp (-2.15219) ≤ 0.11624 := by
    apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  have h₃ := pow_le_pow_left₀ (exp_pos _).le h₂ 4
  rw [←exp_nat_mul] at h₃
  have h₄ : (0^2-q^2)/50+0.82*τ ≤ ↑(4:ℕ)*(-2.15219:ℝ) := by
    norm_num
    linarith only [ht,pow_le_pow_left₀ (by linarith : 0 ≤ 20.747+τ) hq 2,sq_nonneg τ]
  rw [gamma_ratio 0 q,mul_mul_mul_comm,←exp_add]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 0.1002))
    ((exp_le_exp.mpr h₄).trans h₃) (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem radii {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    3.747 ≤ Ref.R z ∧ Ref.R z ≤ 3.748+0.038*(z-17) := by
  have hs : 3.747 ≤ Ref.R 17 := by
    unfold Ref.R;rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)];norm_num
  have ht : Ref.R 17 ≤ 3.748 := by
    unfold Ref.R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have hv : Ref.R 26 ≤ 4.09 := by
    unfold Ref.R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  constructor
  · exact hs.trans (Ref.mono_R (by rw [abs_of_pos (by norm_num : 0 < (17:ℝ)+6.8),
      abs_of_pos (by linarith : 0 < z+6.8)];linarith))
  rcases hl.eq_or_lt with h|h
  · subst z;linarith
  rcases hu.eq_or_lt with h'|h'
  · subst z;linarith
  have hh := AppendixE.Ref.Rweak 17 26 (show 0 < (26-z)/9 by linarith)
    (show 0 < (z-17)/9 by linarith) (by ring)
  rw [show (26-z)/9*17+(z-17)/9*26 = z by ring] at hh
  simp_rw [←Ref.radius_eq] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht (show 0 ≤ 26-z by linarith),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ z-17 by linarith)]

def T (r : ℝ) := 7.695 + 0.23*(r-3.50) - 0.21*100/16
def low (R r : ℝ) := 0.04*r^2-0.00144*(r+2.91)^2-0.085*(r-R)-0.002-0.21*(T r-r)
def high (τ R r : ℝ) :=
  0.04*r^2-0.00088*(r+0.08*(17+τ))^2-0.085*(r-R)+0.075+0.011*τ+0.0008-0.21*(T r-r)+0.0599

theorem low_secant {r R : ℝ} (hl : 3.747 ≤ R) (hr : R ≤ r) :
    -0.071+0.35*(r-R) ≤ low R r := by
  unfold low T
  linarith only [hl,hr,sq_nonneg (r-3.747)]

theorem high_secant {r R τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 9)
    (hl : 3.747 ≤ R) (hh : R ≤ 3.748+0.038*τ) (hr : r ≤ R) (hr' : 2.16 ≤ r) :
    high τ R r ≤ B τ - 0.30*(R-r) := by
  have hs : high τ R r + 0.30*(R-r) ≤ high τ R R := by
    unfold high T
    linarith only [mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ 0.03912*(r+R)-0.0001408*(17+τ)+0.0767-0.30 by linarith)]
  have hw : high τ R R ≤ high τ (3.748+0.038*τ) (3.748+0.038*τ) := by
    unfold high T
    linarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 0.03912*(R+(3.748+0.038*τ))-0.0001408*(17+τ)+0.1617 by linarith)]
  unfold high T at *
  unfold B
  linarith only [hs,hw,mul_nonneg ht (sub_nonneg.mpr hu),ht]

theorem after17 {z x : ℝ} {J j : ℝ → ℝ} (hl : 17 ≤ z) (hu : z ≤ 26)
    (hx : z+2.16 ≤ x)
    (hd : ∀ y ∈ uIcc (Ref.right z) x, HasDerivAt J (j y * γ y) y)
    (hj : ∀ y ∈ uIcc (Ref.right z) x,
      (Ref.right z ≤ y → low (Ref.R z) (y-z) ≤ j y) ∧
      (y ≤ Ref.right z → j y ≤ high (z-17) (Ref.R z) (y-z)))
    (href : γ (Ref.right z)*(0.0781-0.031*(z-17)-0.150*exp (0.083*(z-17))-
      0.0027*exp (0.40*(z-17))) ≤ J (Ref.right z)) : -0.00000146 ≤ J x := by
  obtain ⟨h₁,h₂⟩ := radii hl hu
  have h₃ : 20.747+(z-17) ≤ Ref.right z := by unfold Ref.right;linarith
  have ht : 0 ≤ z-17 := by linarith
  have ha := target ht h₃
  have hb := mul_pos (AppendixD.Force.gamma_pos (Ref.right z)) (exterior_surplus ht)
  have hc := switch_motion ht (by linarith) (by linarith : 0 ≤ Ref.right z)
    (by unfold Ref.right;linarith) hd
  have hh : J (Ref.right z) - γ (Ref.right z)*(0.024*exp (0.69*(z-17))) ≤ J x := by
    apply hc
    intro y hy
    obtain ⟨ha',hb'⟩ := hj y hy
    have hm : z+2.16 ≤ y := le_trans (le_min (by linarith) hx) hy.1
    constructor
    · intro hh
      have hw := ha' hh
      unfold Ref.right at *
      have hs := low_secant (r:=y-z) h₁ (by linarith)
      linarith only [hs,hw]
    intro hh
    have hw := hb' hh
    unfold Ref.right at *
    have hs := high_secant (r:=y-z) ht (by linarith) h₁ h₂ (by linarith) (by linarith)
    linarith only [hs,hw]
  linarith only [ha,hb,href,hh]

#print axioms signed_move
#print axioms charge_bound
#print axioms after17
end AppendixE.End.Term
