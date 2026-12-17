import EEndTerminal
import EEndRemoval

/-! Exact geometry of the ray credit for z ≥ 17, its derivative,
the terminal derivative supports and the finite list of scalar inputs
still needed for the numerical comparison. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2200000

theorem tail_compl (x : ℝ) : tail x = 1-G x := by
  unfold tail G
  rw [←probReal_compl_eq_one_sub measurableSet_Iic,compl_Iic]

theorem tail19 {x : ℝ} (hx : 19.16 ≤ x) : tail x ≤ 1.24*γ x := by
  have hp : 0 < x/5 := by linarith
  have hs := (AppendixD.two_mills hp).2
  have ht : 3.832 ≤ x/5 := by linarith
  have hh : 5*((x/5)^2+2) ≤ 1.24*(x/5)*((x/5)^2+3) := by
    linarith only [ht,sq_nonneg (x/5-3.832),pow_nonneg (sub_nonneg.mpr ht) 3]
  rw [tail_eq]
  unfold γ AppendixD.Force.gamma
  rw [AppendixD.Switch.phi_eq]
  apply le_of_mul_le_mul_left _ (show 0 < x/5*((x/5)^2+3) by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_right hh (NormalTail.phi_pos (x/5)).le]

def terminal (z ε : ℝ) (I : ℝ → ℝ) (y : ℝ) :=
  potential z+residual γ (F z) (right z) y+residual γ (δ z) (left z) y-
   0.085*D γ y (right z)-ε-0.16691*tail y+I y

def slopeJ (z : ℝ) (i : ℝ → ℝ) (y : ℝ) :=
  0.04*(y-z)^2-stiffness z*(v z y)^2-0.085*(y-right z)+
    lastP (A (-z)) (alpha z) (beta (-z)) (u z) (v z y)+i y

theorem at_reference (z ε : ℝ) (I : ℝ → ℝ) :
    terminal z ε I (right z) =
      potential z+(∫ x, δ z x ∂group z)-ε-0.16691*tail (right z)+I (right z) := by
  have h₁ : D γ (right z) (right z) = 0 := by simp [D]
  have h₂ : residual γ (F z) (right z) (right z) = 0 := by simp [residual]
  have h₃ : residual γ (δ z) (left z) (right z) = (∫ x, δ z x ∂group z) := by
    rw [group,AppendixD.Force.gamma_int measurableSet_Ioc,residual,
      intervalIntegral.integral_of_le (ordered z).le]
  rw [terminal,h₁,h₂,h₃]
  ring

theorem residual_deriv {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (residual γ f a) (f x*γ x) x := by
  have hc : Continuous (fun x => f x*γ x) := hf.mul gammaCont
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem terminal_deriv {I i : ℝ → ℝ} {y : ℝ} (z ε : ℝ)
    (hi : HasDerivAt I (i y*γ y) y) :
    HasDerivAt (terminal z ε I) (slopeJ z i y*γ y) y := by
  have ht : HasDerivAt tail (-γ y) y := by
    rw [show tail = fun t => 1-G t by funext t; exact tail_compl _]
    exact (stateLaw.derivative y).const_sub 1
  have hf : Continuous (F z) := by unfold F w nominal v;fun_prop
  have h₁ := (residual_deriv hf (right z) y).const_add (potential z)
  have h₂ := (h₁.add (residual_deriv (δ_cont z) (left z) y)).sub
    ((stateLaw.diffD (right z) y).const_mul 0.085)
  refine ((((h₂.sub_const ε).sub (ht.const_mul 0.16691))).add hi).congr_deriv ?_
  rw [slopeJ,←lastP_id,F,δ]
  ring

def moment (x : ℝ) := ∫ y in (0:ℝ)..x, y*γ y
def cap (z x : ℝ) := z+Term.T (x-z)
def lateI (z x : ℝ) :=
  0.21*(cap z x*(G (cap z x)-G x)-(moment (cap z x)-moment x))
def iLate (z x : ℝ) :=
  -0.21*(cap z x-x)+0.23*0.21*(G (cap z x)-G x)/γ x

theorem cap_le {z x : ℝ} (hx : x ≤ z+4.81) : x ≤ cap z x := by unfold cap Term.T;linarith

theorem lateI_eq (z x : ℝ) :
    lateI z x = 0.21*∫ t in x..cap z x, (cap z x-t)*γ t := by
  have hc : Continuous (fun y => y*γ y) := continuous_id'.mul gammaCont
  have h₁ : IntervalIntegrable (fun y => cap z x*γ y) volume x (cap z x) :=
    (continuous_const.mul gammaCont).intervalIntegrable _ _
  have he : moment (cap z x)-moment x = ∫ y in x..cap z x, y*γ y := by
    unfold moment
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ x)
      (hc.intervalIntegrable _ _)]
    ring
  rw [lateI,he,G_all]
  simp_rw [sub_mul (cap z x) _ (γ _)]
  rw [intervalIntegral.integral_sub h₁ (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul]

theorem late_deriv (z x : ℝ) : HasDerivAt (lateI z) (iLate z x*γ x) x := by
  have hc : HasDerivAt (cap z) 0.23 x := by
    refine (((((hasDerivAt_id' x).sub_const z).sub_const 3.50).const_mul 0.23 |>.const_add 7.695
      |>.sub_const (0.21*100/16)).const_add z).congr_deriv ?_
    ring
  have hm (y : ℝ) : HasDerivAt moment (y*γ y) y := residual_deriv continuous_id' 0 y
  have h₁ := ((stateLaw.derivative (cap z x)).comp x hc).sub (stateLaw.derivative x)
  have h₂ := ((hm (cap z x)).comp x hc).sub (hm x)
  refine (((hc.mul h₁).sub h₂).const_mul 0.21).congr_deriv ?_
  unfold iLate
  simp only [Pi.sub_apply,Function.comp_apply]
  rw [add_mul _ (_/_) (γ x),div_mul_cancel₀ _ (AppendixD.Force.gamma_pos x).ne']
  ring

theorem late_I_slope {z x : ℝ} (hz : 17 ≤ z) (hl : z+2.16 ≤ x) (hu : x ≤ z+4.81) :
    -0.21*(Term.T (x-z)-(x-z)) ≤ iLate z x ∧
    iLate z x ≤ -0.21*(Term.T (x-z)-(x-z))+0.0599 := by
  have hp := AppendixD.Force.gamma_pos x
  have h₁ := stateLaw.strict.monotone (cap_le hu)
  have h₂ := tail19 (by linarith : 19.16 ≤ x)
  have h₃ : 0 ≤ tail (cap z x) := measureReal_nonneg
  rw [tail_compl] at h₂ h₃
  have hs : 0.23*0.21*(G (cap z x)-G x)/γ x ≤ 0.0599 := by
    rw [div_le_iff₀ hp]
    linarith only [h₂,h₃,hp]
  have ht : 0 ≤ 0.23*0.21*(G (cap z x)-G x)/γ x :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁)) hp.le
  rw [iLate,show cap z x-x = Term.T (x-z)-(x-z) by unfold cap;ring]
  exact ⟨le_add_of_nonneg_right ht,add_le_add le_rfl hs⟩

#print axioms terminal_deriv
#print axioms late_I_slope
end AppendixE.End.Ref

namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 1800000

theorem left17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    13.64+0.97*(z-17) ≤ left z := by
  have ht : R (-17) ≤ 3.36 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have hv : R (-26) ≤ 3.63 := by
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

theorem density17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    M z ≤ 246*γ (right z)*exp (0.40*(z-17)) ∧
    γ (z-4.81) ≤ 284*γ (right z)*exp (0.40*(z-17)) := by
  have hq : right z ≤ 20.748+1.038*(z-17) := by
    unfold right;linarith [(Term.radii hl hu).2]
  have hp := left17 hl hu
  have hp' : 13.64 ≤ left z := by linarith
  have hs := pow_le_pow_left₀ (by linarith [ordered z] : 0 ≤ right z) hq 2
  have ht := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hγ := AppendixD.Force.gamma_pos (right z)
  have ratio (x A c : ℝ) (ha : (right z^2-x^2)/50 ≤ A+0.40*(z-17)) (hb : exp A ≤ c) :
      γ x ≤ c*γ (right z)*exp (0.40*(z-17)) := by
    rw [gamma_ratio (right z) x]
    apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) hγ.le)
    rw [exp_add,mul_comm c,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (exp_pos _).le) hγ.le
  constructor
  · have hg := ratio (left z) 4.889 134
      (by linarith only [hs,ht,pow_le_pow_left₀ (by linarith : 0 ≤ 13.64+0.97*(z-17)) hp 2,hl])
      (by apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial])
    have hm : left z*tail (left z) ≤ 25*γ (left z) := by
      rw [tail_eq]
      unfold γ AppendixD.Force.gamma
      rw [AppendixD.Switch.phi_eq]
      linarith only [NormalTail.mills_upper (left z/5)]
    have hh : M z ≤ tail (left z) := by
      linarith only [mass_tail z, show 0 ≤ tail (right z) from measureReal_nonneg]
    linarith only [mul_le_mul hp' hh (m_pos _).le (by linarith),hm,hg,
      mul_nonneg hγ.le (exp_pos (0.40*(z-17))).le]
  apply ratio (z-4.81) 5.64 284
  · linarith only [hs,ht,hl]
  apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]

theorem E17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26)
    (hA : A z ≤ 0.00041) (ha : alpha z ≤ 0.0027) (hb : beta z ≤ 0.0038)
    (hv : u z ≤ 0.0031) :
    E z (εBound z 0.0005) ≤ 0.0027*γ (right z)*exp (0.40*(z-17)) := by
  have hm := (removal_late (z:=z) (by rw [abs_of_nonneg (by linarith)];exact hu) hA ha hb hv).1
  obtain ⟨hs,ht⟩ := density17 hl hu
  unfold εBound at *
  simp_rw [show γ (z-4.81)*0.0005^2/0.16 = 0.0000015625*γ (z-4.81) by ring] at hm ⊢
  linarith only [hm,hs,ht,mul_nonneg (AppendixD.Force.gamma_pos (right z)).le
    (exp_pos (0.40*(z-17))).le]

#print axioms E17
end AppendixE.End.Ref
