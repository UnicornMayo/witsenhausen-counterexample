import EEndGlobal
import EStateLaw

/-! Errors from removal of a nominal neighbor. The interval estimates
below are stated separately from the bounds on the heat coefficients. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 1800000

def costP (a U : ℝ) := (1+4*a+8*U)*a
def loss (A a B U t : ℝ) :=
  A + 0.32*U^2 + (costP a U+(4*U-0.64)*U)*t^2 + B*(t^3-3*U*t) -
    (3*B*(t^2-U)-3.28*U*t)^2

theorem removal_id (z x : ℝ) : -δ z x = loss (A z) (alpha z) (beta z) (u z) (v z x) := by
  unfold δ absent w nominal loss costP
  ring

theorem cubic {t U h : ℝ} (ht : |t| ≤ h) (hu : 0 ≤ U) (hb : 3*U ≤ h^2) :
    |t^3-3*U*t| ≤ h^3 := by
  have ht' : t^2 ≤ h^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hs : |t^2-3*U| ≤ h^2 := abs_le.mpr ⟨by linarith [sq_nonneg t],by linarith⟩
  rw [show t^3-3*U*t = (t^2-3*U)*t by ring,abs_mul]
  exact (mul_le_mul hs ht (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem removal_strip {A a B U t : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hB' : B ≤ 0.019) (hU : 0 ≤ U) (hU' : U ≤ 0.004)
    (ht : |t| ≤ 0.153) :
    -0.00015 ≤ loss A a B U t ∧
    loss A a B U t ≤ A+0.32*U^2+(costP a U+0.153*B)*0.153^2 := by
  have ht' : t^2 ≤ 0.153^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hc := cubic ht hU (by linarith)
  have hp : 0 ≤ costP a U := by unfold costP;positivity
  have hsq : |3*B*(t^2-U)-3.28*U*t| ≤ 0.0034 := by
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul (3.28*U) t,abs_of_nonneg (show 0 ≤ 3*B by positivity),
      abs_of_nonneg (show 0 ≤ 3.28*U by positivity)]
    have hs : |t^2-U| ≤ 0.153^2 := abs_le.mpr ⟨by linarith [sq_nonneg t],by linarith⟩
    exact (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hB' (by norm_num : (0:ℝ) ≤ 3)) hs
        (abs_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hU' (by norm_num : (0:ℝ) ≤ 3.28)) ht
        (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have hb := mul_le_mul hB' hc (abs_nonneg _) (by norm_num)
  rw [←abs_of_nonneg hB,←abs_mul] at hb
  have hh := pow_le_pow_left₀ (abs_nonneg _) hsq 2
  rw [sq_abs] at hh
  unfold loss
  constructor
  · have hs : (4*U-0.64)*U*t^2 ≥ -0.64*0.004*0.153^2 := by
      have h₁ : 0.64-4*U ≤ 0.64 := by linarith
      linarith only [mul_le_mul (mul_le_mul h₁ hU' hU (by norm_num)) ht'
        (sq_nonneg _) (by norm_num)]
    linarith only [hA,hh,hs,(abs_le.mp hb).1,mul_nonneg hp (sq_nonneg t),sq_nonneg U]
  have hs : (4*U-0.64)*U*t^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hU) (sq_nonneg _)
  linarith only [hs,mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hB,
    mul_le_mul_of_nonneg_left ht' hp,sq_nonneg (3*B*(t^2-U)-3.28*U*t)]

theorem centered (z : ℝ) : (∫ x, v z x ∂group z) = 0 := by
  unfold v
  rw [integral_const_mul,integral_sub (int_group z continuous_id') (integrable_const _),
    integral_const,smul_eq_mul]
  change k z*((∫ x, x ∂group z)-M z*b z) = 0
  rw [b,mul_div_cancel₀ _ (m_pos _).ne',sub_self,mul_zero]

theorem u_pos (z : ℝ) : 0 ≤ u z :=
  div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (m_pos _).le

theorem δ_cont (z : ℝ) : Continuous (δ z) := by
  unfold δ w nominal absent v
  fun_prop

def lossBound (a B U : ℝ) := U*(costP a U+0.278*B+(4*U-0.32)*U)

theorem removal_mean {z : ℝ} (hz : |z| ≤ 26) (ε : ℝ) :
    E z ε ≤ M z*lossBound (alpha z) (beta z) (u z) + ε := by
  let C := A z + 0.32*(u z)^2
  let K := costP (alpha z) (u z)+(4*u z-0.64)*u z+0.278*beta z
  let J := 3*beta z*u z
  have hc : Integrable (fun x => C+K*(v z x)^2) (group z) := int_group z (by unfold v;fun_prop)
  have hi := int_group z ((v_cont z).pow 2)
  have hj := (int_group z (v_cont z)).const_mul J
  have he : (∫ x, -δ z x ∂group z) ≤
      ∫ x, C+K*(v z x)^2-J*v z x ∂group z := by
    apply integral_mono_ae ((int_group z (δ_cont z)).neg) (hc.sub' hj)
    filter_upwards [ae_restrict_mem (μ:=source) (measurableSet_Ioc (a:=left z) (b:=right z))] with x hx
    change -δ z x ≤ C+K*(v z x)^2-J*v z x
    have hv := (abs_le.mp (on_group hz (Ioc_subset_Icc_self hx))).2
    rw [removal_id]
    unfold C K J loss
    linarith only [sq_nonneg (3*beta z*((v z x)^2-u z)-3.28*u z*v z x),
      mul_le_mul_of_nonneg_left hv (mul_nonneg (nominal_signs hz).2 (sq_nonneg (v z x)))]
  have hi' : Integrable (fun x => (v z x)^2) (group z) := hi
  rw [integral_neg,integral_sub hc hj,integral_add (integrable_const _) (hi'.const_mul _),
    integral_const,smul_eq_mul,integral_const_mul,integral_const_mul,centered] at he
  change -(∫ x, δ z x ∂group z) ≤ M z*C+K*P z-J*0 at he
  rw [show P z=M z*u z by rw [u,mul_div_cancel₀ _ (m_pos _).ne']] at he
  unfold C K J at he
  unfold E credit lossBound
  linarith only [he]

theorem removal_actual {z x : ℝ} (hz : |z| ≤ 26)
    (hb : beta z ≤ 0.019) (hu : u z ≤ 0.004) (ht : |v z x| ≤ 0.153) :
    -0.00015 ≤ -δ z x ∧
    -δ z x ≤ A z+0.32*(u z)^2+(costP (alpha z) (u z)+0.153*beta z)*0.153^2 := by
  rw [removal_id]
  exact removal_strip (A_nonneg z) (nominal_signs hz).1 (nominal_signs hz).2 hb (u_pos z) hu ht

theorem mirror_D (x h : ℝ) : D γ (-x) (-h) = D γ x h := by
  have hs := intervalIntegral.integral_comp_neg (a:=h) (b:=x)
    (fun y => (y- -h)*γ y)
  have he (y : ℝ) : γ (-y) = γ y := by unfold γ AppendixD.Force.gamma AppendixA.phi;rw [show (-y/5)^2=(y/5)^2 by ring]
  simp only [he,show ∀ y, -y- -h = -(y-h) by intro y;ring,neg_mul] at hs
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_symm (a:=-h) (b:=-x)] at hs
  exact (neg_injective hs).symm

def εBound (z e : ℝ) := γ (z-4.81) * e^2/0.16

theorem removal_debit {z p e : ℝ} (hz : 7.30 ≤ z) (hu : z ≤ 26) (hp : z-4.81 ≤ p)
    (he : ∀ x ∈ uIcc (left z) p, |δ z x| ≤ e) :
    -εBound z e ≤ residual γ (δ z) p (left z)+0.08*D γ (-p) (right (-z)) := by
  let c := γ (z-4.81)
  have hc : 0 < c := AppendixD.Force.gamma_pos _
  have hq : z-4.81 ≤ left z := by
    have hs : R (-26) ≤ 3.60 := by
      unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
    have ht : R (-z) ≤ R (-26) := mono_R
      (by rw [abs_of_neg (by linarith : -z+6.8 < 0),
        abs_of_neg (by norm_num : (-26:ℝ)+6.8 < 0)];linarith)
    unfold left;linarith
  have hi : Initial G (left z) p c := stateLaw.initial_of_bound fun x hx =>
    gamma_anti (by
      have ht : z-4.81 ≤ x := le_trans (le_min hq hp) hx.1
      rw [abs_of_nonneg (by linarith : 0 ≤ z-4.81)]
      exact ht)
  have hd := stateLaw.debit_floor hi
  have hh := (abs_le.mp (stateLaw.residual_le (δ_cont z) he)).2
  have hs := sq_nonneg (0.2*|G p-G (left z)|-2.5*c*e)
  have ht : |G p-G (left z)|^2 ≤ 2*c*D γ p (left z) := by rwa [sq_abs]
  rw [show right (-z) = -left z by unfold right left;ring,mirror_D,residual,
    intervalIntegral.integral_symm]
  change -(c*e^2/0.16) ≤ -residual γ (δ z) (left z) p + 0.08*D γ p (left z)
  rw [show c*e^2/0.16 = 6.25*c*e^2 by ring]
  apply le_of_mul_le_mul_left _ hc
  linarith only [ht,hs,mul_le_mul_of_nonneg_left hh hc.le]

def centeredSquare (z x : ℝ) := (v z x)^2-u z

theorem centeredSquare_zero (z : ℝ) : residual γ (centeredSquare z) (left z) (right z) = 0 := by
  rw [residual,intervalIntegral.integral_of_le (ordered z).le]
  change (∫ x in Ioc (left z) (right z), centeredSquare z x * AppendixD.Force.gamma x) = 0
  rw [←AppendixD.Force.gamma_int measurableSet_Ioc]
  change (∫ x, (v z x)^2-u z ∂group z) = 0
  have hi : Integrable (fun x => (v z x)^2) (group z) := int_group z ((v_cont z).pow 2)
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul]
  change P z-M z*u z = 0
  rw [u,mul_div_cancel₀ _ (m_pos _).ne',sub_self]

theorem site_mismatch {z p q η : ℝ} (hp : p < q) (hη : 0 ≤ η) (hη' : η ≤ 1.76)
    (ha : Strip G (centeredSquare z) (G q-G p) (left z) p)
    (hb : Strip G (centeredSquare z) (G q-G p) (right z) q) :
    2*(G q-G p)*η*((∫ x in Ioc p q, (v z x)^2 ∂source)/(G q-G p)-u z)^2 ≤
      0.005*(D γ q (right z)+D γ (-p) (right (-z))) := by
  have hm : 0 < G q-G p := sub_pos.mpr (stateLaw.strict hp)
  have hs := stateLaw.site_mismatch (f:=centeredSquare z)
    (by unfold centeredSquare v;fun_prop) hm hη hη' ha hb (centeredSquare_zero z)
  have hi : IntervalIntegrable (fun x => (v z x)^2 * γ x) volume p q :=
    (((v_cont z).pow 2).mul gammaCont).intervalIntegrable _ _
  have ht : residual γ (centeredSquare z) p q =
      (∫ x in Ioc p q, (v z x)^2 ∂source) - u z*(G q-G p) := by
    unfold residual centeredSquare
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hi (gammaCont.intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const_mul,← G_all,intervalIntegral.integral_of_le hp.le,
      AppendixD.Force.gamma_int measurableSet_Ioc]
  rw [ht,sub_div,mul_div_cancel_right₀ _ hm.ne'] at hs
  rw [show right (-z) = -left z by unfold right left;ring,mirror_D]
  exact hs

#print axioms removal_mean
#print axioms removal_actual
#print axioms removal_debit
#print axioms site_mismatch
end AppendixE.End.Ref

namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 1700000

def polyE (a U : ℝ) := 2.64*U+a+4*(a+U)^2
def polyB (B U t : ℝ) := 3*B*t^2+3.28*U*t
def lastP (A a B U t : ℝ) :=
  A+1.32*U^2-polyE a U*t^2+B*(3*U*t-t^3)-(3*B*(t^2-U)+3.28*U*t)^2

theorem lastP_id (z x : ℝ) :
    w (-z) (-x)+absent z x =
      lastP (A (-z)) (alpha z) (beta (-z)) (u z) (v z x) := by
  rw [neg_w]
  unfold nominal absent lastP polyE
  ring

theorem lastP_bounds {a B U t : ℝ} (A : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (hu : 0 ≤ U) (ht : 0 ≤ t) (hs : U ≤ t^2) :
    -polyE a U*t^2 - B*t^3 - (polyB B U t)^2 ≤ lastP A a B U t - A ∧
    lastP A a B U t - A ≤ 1.32*U^2 + 2*B*U*√U := by
  have hv : 0 ≤ polyE a U := by unfold polyE;positivity
  unfold lastP
  constructor
  · have h₁ : 0 ≤ 3*B*(t^2-U)+3.28*U*t :=
      add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs)) (by positivity)
    have h₂ : 3*B*(t^2-U)+3.28*U*t ≤ polyB B U t := by
      unfold polyB;linarith only [mul_nonneg hb hu]
    linarith only [pow_le_pow_left₀ h₁ h₂ 2,sq_nonneg U,mul_nonneg hb (mul_nonneg hu ht)]
  have h₁ : 3*U*t-t^3 ≤ 2*U*√U := by
    have he : (t-√U)^2*(t+2*√U) = t^3-3*(√U)^2*t+2*(√U)^2*√U := by ring
    rw [Real.sq_sqrt hu] at he
    linarith only [he,mul_nonneg (sq_nonneg (t-√U)) (show 0 ≤ t+2*√U by positivity)]
  linarith only [mul_nonneg hv (sq_nonneg t),mul_le_mul_of_nonneg_left h₁ hb,
    sq_nonneg (3*B*(t^2-U)+3.28*U*t)]

theorem lastP_late {A a B U t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.0027)
    (hb : 0 ≤ B) (hb' : B ≤ 0.68) (hb'' : B ≤ 5.5*A)
    (hu : 0 ≤ U) (hu' : U ≤ 0.0031) (ht : 0 ≤ t) (ht' : t ≤ 0.278) (hs : U ≤ t^2) :
    -0.002 ≤ lastP A a B U t ∧ lastP A a B U t ≤ A+0.0008 := by
  obtain ⟨hl,hh⟩ := lastP_bounds A ha hb hu ht hs
  have he : polyE a U ≤ 0.012 := by
    unfold polyE
    linarith only [ha',hu',pow_le_pow_left₀ (add_nonneg ha hu) (add_le_add ha' hu') 2]
  have hk := mul_le_mul he (pow_le_pow_left₀ ht ht' 2) (sq_nonneg _) (by norm_num)
  have h₁ : 18*B^2*t^4 ≤ 0.074*B := by
    have h₂ := mul_le_mul hb' (pow_le_pow_left₀ ht ht' 4) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h₂ hb,hb]
  have h₂ : 2*(3.28*U*t)^2 ≤ 0.00002 := by
    have h₃ := mul_le_mul hu' ht' ht (by norm_num)
    linarith only [pow_le_pow_left₀ (mul_nonneg hu ht) h₃ 2]
  have h₃ : (polyB B U t)^2 ≤ 0.074*B+0.00002 := by
    unfold polyB
    linarith only [h₁,h₂,sq_nonneg (3*B*t^2-3.28*U*t)]
  have h₄ : 2*B*U*√U ≤ 0.0005 := by
    have h₅ : √U ≤ 0.056 := by rw [sqrt_le_left (by norm_num)];linarith
    linarith only [mul_le_mul (mul_le_mul hb' hu' hu (by norm_num)) h₅ (sqrt_nonneg _) (by norm_num)]
  exact ⟨by linarith only [hl,hk,h₃,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 3) hb,hb'',hb],
    by linarith only [hh,h₄,pow_le_pow_left₀ hu hu' 2]⟩

#print axioms lastP_late
end AppendixE.End.Ref

namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 1700000

theorem removal_late {z : ℝ} (hz : |z| ≤ 26)
    (hA : A z ≤ 0.00041) (ha : alpha z ≤ 0.0027) (hb : beta z ≤ 0.0038)
    (hu : u z ≤ 0.0031) :
    E z (εBound z 0.0005) ≤ M z*0.0000091+εBound z 0.0005 ∧
    ∀ x, |v z x| ≤ 0.153 → |δ z x| ≤ 0.0005 := by
  obtain ⟨h₁,_⟩ := nominal_signs hz
  have hs := u_pos z
  have hp : costP (alpha z) (u z) ≤ 0.0028 := by
    unfold costP
    have hk : 1+4*alpha z+8*u z ≤ 1.0356 := by linarith
    exact (mul_le_mul hk ha h₁ (by norm_num)).trans (by norm_num)
  have hh : lossBound (alpha z) (beta z) (u z) ≤ 0.0000091 := by
    have hk : costP (alpha z) (u z)+0.278*beta z+(4*u z-0.32)*u z ≤
        0.00386-0.3076*u z := by
      linarith only [hp,hb,mul_le_mul_of_nonneg_left hu hs]
    unfold lossBound
    linarith only [mul_le_mul_of_nonneg_left hk hs,hu,sq_nonneg (u z-0.0031)]
  refine ⟨(removal_mean hz _).trans (add_le_add (mul_le_mul_of_nonneg_left hh (m_pos _).le) le_rfl),?_⟩
  intro x hx
  obtain ⟨h₃,h₄⟩ := removal_actual hz (by linarith) (by linarith) hx
  exact abs_le.mpr ⟨by linarith only [h₄,pow_le_pow_left₀ hs hu 2,hp,hb,hA],by linarith only [h₃]⟩

#print axioms removal_late
end AppendixE.End.Ref
