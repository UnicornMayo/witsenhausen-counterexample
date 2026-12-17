import DForceReduction
import DTiltNumbers

/-! Interpolate the normalized prefix moment after division by the
log-affine function with endpoint values 110 and 9850. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real Bayes NormalTail AppendixA
set_option maxHeartbeats 1500000

def logCap (u v : ℝ) := u*log 110+v*log 9850
def aLog (y : ℝ) := -22+(y+4.40)^2/50
def bLog (y h : ℝ) := 0.64*max h 0+((y+4.40)^2-(y+h)^2)/50
def early (y : ℝ) := exp (-22)/gamma (y+4.40)
def ratio (y h : ℝ) := exp (bLog y h)
def T (y : ℝ) := 1.22*(early y+∫ h in Icc (-4.35) 4.40, ratio y h)

theorem ratio_int (y : ℝ) : IntegrableOn (ratio y) (Icc (-4.35) 4.40) := by
  apply Continuous.integrableOn_Icc
  unfold ratio bLog
  fun_prop

theorem ratio_branch (y h : ℝ) : ratio y h * gamma (y+4.40) =
    exp (0.64*max h 0)*gamma (y+h) := by
  unfold ratio bLog gamma phi
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    ← exp_add,← exp_add]
  congr 3
  ring

theorem early_log (y : ℝ) : early y = 5*√(2*π)*exp (aLog y) := by
  unfold early gamma phi aLog
  rw [show -22+(y+4.40)^2/50 = -22-(-(((y+4.40)/5)^2)/2) by ring,exp_sub]
  field_simp

theorem ratio_log (y h : ℝ) :
    ratio y h = phi (y/5)/phi ((y+4.40)/5)*exp (0.64*max h 0-y*h/25-h^2/50) := by
  unfold ratio bLog phi
  rw [div_div_div_cancel_right₀ (by positivity : √(2*π) ≠ 0),← exp_sub,← exp_add]
  congr 1
  ring

theorem endpoint {y : ℝ} (h : y = 7.50 ∨ y = 25.22) :
    T y ≤ if y = 7.50 then 110 else 9850 := by
  obtain ⟨ha,hb⟩ := prefix_exp h
  have hc := tilt_integral h
  have hd : 0 ≤ phi (y/5)/phi ((y+4.40)/5) := by unfold phi; positivity
  unfold T early gamma
  simp_rw [ratio_log,integral_const_mul]
  have he := mul_le_mul hc hb hd (by split <;> norm_num)
  rcases h with rfl|rfl <;> norm_num at he ⊢ <;> linarith only [ha,he]

variable {y u v : ℝ}

theorem Mix.normalized (h : Mix y u v) (A : ℝ → ℝ)
    (ha : A y ≤ u*A 7.50+v*A 25.22) :
    exp (A y)/exp (logCap u v) ≤ u*(exp (A 7.50)/110)+v*(exp (A 25.22)/9850) := by
  have hh := h.weighted_exp (A 7.50-log 110) (A 25.22-log 9850)
  rw [exp_sub (A 7.50),exp_sub (A 25.22),exp_log (by norm_num : (0:ℝ)<110),
    exp_log (by norm_num : (0:ℝ)<9850)] at hh
  rw [← exp_sub]
  apply le_trans _ hh
  rw [exp_le_exp,logCap]
  linarith only [ha]

theorem Mix.early (h : Mix y u v) :
    Force.early y/exp (logCap u v) ≤
      u*(Force.early 7.50/110)+v*(Force.early 25.22/9850) := by
  have hq : aLog y ≤ u*aLog 7.50+v*aLog 25.22 := by
    unfold aLog
    rw [h.level]
    have hv := mul_nonneg h.fst h.snd
    have hh := congrArg (fun t : ℝ => t^2) h.add
    nlinarith only [h.add,hh,hv,congrArg (fun t : ℝ => t*u) h.add]
  simp_rw [early_log]
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (h.normalized aLog hq)
    (show 0 ≤ 5*√(2*π) by positivity)).trans (le_of_eq (by ring))

theorem Mix.ratio (h : Mix y u v) (z : ℝ) :
    Force.ratio y z/exp (logCap u v) ≤
      u*(Force.ratio 7.50 z/110)+v*(Force.ratio 25.22 z/9850) := by
  refine h.normalized (fun b => bLog b z) ?_
  dsimp only [bLog]
  rw [h.level]
  exact le_of_eq (by linear_combination -(0.64*max z 0+(4.40^2-z^2)/50)*h.add)

theorem Mix.cap (h : Mix y u v) : T y ≤ exp (logCap u v) := by
  have h₁ := (ratio_int 7.50).div_const 110
  have h₂ := (ratio_int 25.22).div_const 9850
  have hh := integral_mono ((ratio_int y).div_const (exp (logCap u v)))
    ((h₁.const_mul u).add (h₂.const_mul v)) (fun z => h.ratio z)
  rw [integral_add' (h₁.const_mul u) (h₂.const_mul v),integral_const_mul,integral_const_mul,
    integral_div,integral_div,integral_div] at hh
  have ha : T 7.50 ≤ 110 := by simpa using endpoint (.inl rfl)
  have hb : T 25.22 ≤ 9850 := by
    have hh₀ := endpoint (y:=25.22) (.inr rfl)
    exact hh₀.trans (by norm_num)
  have he : T y / exp (logCap u v) ≤ u*(T 7.50/110)+v*(T 25.22/9850) := by
    unfold T
    rw [mul_div_assoc,add_div]
    linarith only [h.early,hh]
  rw [← div_le_one (exp_pos _)]
  exact he.trans (by linarith only [h.add,mul_le_mul_of_nonneg_left ha h.fst,
    mul_le_mul_of_nonneg_left hb h.snd])

theorem Mix.charge (h : Mix y u v) :
    0.004211 * exp (logCap u v)^(3/8:ℝ) < savings ((y+4.40)/5) := by
  rw [← exp_mul,logCap,show (u*log 110+v*log 9850)*(3/8) =
    u*(log 110*(3/8))+v*(log 9850*(3/8)) by ring]
  have hh := h.weighted_exp (log 110*(3/8)) (log 9850*(3/8))
  rw [← rpow_def_of_pos (by norm_num : (0:ℝ) < 110),
    ← rpow_def_of_pos (by norm_num : (0:ℝ) < 9850)] at hh
  linarith only [hh,h.reduction,h.add,h.fst,h.snd,
    mul_le_mul_of_nonneg_left interaction_exp.1.le h.fst,
    mul_le_mul_of_nonneg_left interaction_exp.2.le h.snd]

end AppendixD.Force
