import EOddsIntegral
import ESpaceMoment

/-! Rational bounds for the Gaussian tail divided by its density.
Near zero use the normalization and two integrated polynomial supports.
Elsewhere use the cubic Mills estimates already proved in Appendix C. -/
noncomputable section
namespace AppendixE.Odds
open Real Set MeasureTheory AppendixD AppendixD.Bayes AppendixD.Force AppendixA AppendixA.Finish NormalTail
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {x w l h a b u v r t : ℝ}

def trial₄ (x : ℝ) := trial (x/4)
theorem highExp (hr : 0 < r) (hy : 0 ≤ trial₄ x)
    (hs : 1 ≤ r*(trial₄ x)^128) : exp x ≤ r := by
  have he : trial₄ x ≤ exp (-(x/4)/32) := exp_three _
  have hv := pow_le_pow_left₀ hy he 128
  rw [←exp_nat_mul,show (↑(128:ℕ):ℝ)*(-(x/4)/32) = -x by norm_num; ring,exp_neg] at hv
  have hb := hs.trans (mul_le_mul_of_nonneg_left hv hr.le)
  rwa [←div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hb

theorem lowExp (hr : 0 < r) (hy : 0 ≤ trial₄ (-x))
    (hs : r ≤ (trial₄ (-x))^128) : r ≤ exp x := by
  have he := highExp (x:=-x) (r:=1/r) (by positivity) hy (by
    rw [div_mul_eq_mul_div,one_mul,one_le_div hr]
    exact hs)
  rw [exp_neg,←one_div,one_div_le_one_div (exp_pos _) hr] at he
  exact he

theorem T_cubic (hx : 0 ≤ x)
    (hl : l*Cubic.A (x/5) ≤ 5*Cubic.B (x/5))
    (hu : 5*Cubic.D (x/5) ≤ h*Cubic.C (x/5)) :
    T x ∈ Icc l h := by
  have hg : 0 < φ (x/5) := NormalTail.phi_pos _
  unfold T γ gamma Space.G
  rw [←normal_phi]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < Cubic.A (x/5) by unfold Cubic.A; positivity)
    linarith only [mul_le_mul_of_nonneg_right hl hg.le,Cubic.lower (x/5)]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < Cubic.C (x/5) by unfold Cubic.C; positivity)
  linarith only [mul_le_mul_of_nonneg_right hu hg.le,Cubic.upper (x/5)]

theorem T_zero : T 0 ∈ Icc 6.26657 6.26658 := by
  have h₀ : Q 0 = 1/2 := by
    unfold Q φ c
    rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_gaussian_Ioi]
    have h₁ : 0 < √(π / (1/2)) := by positivity
    field_simp
  unfold T γ gamma Space.G phi
  rw [zero_div,h₀,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero]
  have hu : √(2*π) ≤ 2.506632 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d20]⟩
  have hl : 2.506628 ≤ √(2*π) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith only [pi_gt_d20])
  constructor <;> field_simp <;> linarith

def lo (x : ℝ) := x-x^3/150
def hi (x : ℝ) := lo x+0.78*x^5/12500
theorem small (hx : 0 ≤ x) : I 0 x ∈ Icc (lo x) (hi x) := by
  let f := fun z : ℝ => 1-z^2/50
  let g := fun z : ℝ => 1-z^2/50 + 0.78*(z^2/50)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hE : Continuous (E 0) := by unfold E; fun_prop
  have ha (z : ℝ) : HasDerivAt lo (f z) z := by
    unfold lo f
    exact ((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 150)).congr_deriv
      (by norm_num; ring)
  have hb (z : ℝ) : HasDerivAt hi (g z) z := by
    unfold hi g
    exact ((ha z).add ((((hasDerivAt_id' z).pow 5).const_mul 0.78).div_const 12500)).congr_deriv
      (by unfold f; norm_num; ring)
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha t)
    (hf.intervalIntegrable 0 x)
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hb t)
    (hg.intervalIntegrable 0 x)
  rw [show lo 0=0 by norm_num [lo],sub_zero] at hl
  rw [show hi 0=0 by norm_num [lo,hi],sub_zero] at hu
  rw [integral,←hl,←hu]
  constructor
  · apply intervalIntegral.integral_mono_on hx (hf.intervalIntegrable _ _) (hE.intervalIntegrable _ _)
    intro y _
    unfold f E
    exact le_trans (by linarith : 1-y^2/50 ≤ -(2*0*y+y^2)/50+1) (add_one_le_exp _)
  apply intervalIntegral.integral_mono_on hx (hE.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  intro y _
  exact (Space.exp_quad (x:=-(2*0*y+y^2)/50) (by nlinarith)).trans_eq (by unfold g; ring)

theorem T_small (hx : 0 ≤ x) (ha : a ≤ exp (x^2/50)) (hb : exp (x^2/50) ≤ b)
    (ha' : 0 ≤ a) (hc : hi x ≤ 6.26657)
    (hl : l ≤ a*(6.26657-hi x)) (hu : b*(6.26658-lo x) ≤ h)
    (hl' : u ≤ a*(6.26657+lo x)) (hu' : b*(6.26658+hi x) ≤ v) :
    T x ∈ Icc l h ∧ T (-x) ∈ Icc u v := by
  have hm := small hx
  have hz := T_zero
  have hn : 0 ≤ I 0 x := by
    have hh := I_mono 0 hx
    simpa only [I,add_zero,sub_self,zero_div] using hh
  have hb' := (exp_pos _).le.trans hb
  have hE : E 0 x = (exp (x^2/50))⁻¹ := by
    unfold E
    rw [←exp_neg]; congr 1; ring
  have hp := I_tail 0 x
  have hq := I_back 0 x
  rw [zero_add,hE,inv_mul_eq_div] at hp
  rw [neg_zero,zero_sub,hE,inv_mul_eq_div] at hq
  have hr : T x=exp (x^2/50)*(T 0-I 0 x) := by
    rw [hp,sub_sub_cancel,mul_div_cancel₀ _ (exp_pos _).ne']
  have hs : T (-x)=exp (x^2/50)*(T 0+I 0 x) := by
    rw [show T 0+I 0 x=T (-x)/exp (x^2/50) by linarith only [hq],
      mul_div_cancel₀ _ (exp_pos _).ne']
  rw [hr,hs]
  exact ⟨⟨hl.trans (mul_le_mul ha (by linarith [hz.1,hm.2]) (by linarith) (exp_pos _).le),
    (mul_le_mul hb (by linarith [hz.2,hm.1]) (by linarith [hz.1,hm.2]) hb').trans hu⟩,
    ⟨hl'.trans (mul_le_mul_of_nonneg_left (add_le_add hz.1 hm.1) ha' |>.trans
      (mul_le_mul_of_nonneg_right ha (by linarith [hz.1]))),
    (mul_le_mul hb (add_le_add hz.2 hm.2) (by linarith [hz.1]) hb').trans hu'⟩⟩

#print axioms T_small
#print axioms T_cubic
end AppendixE.Odds
