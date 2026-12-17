import EEndJetNumbers
import EEndJetResidue

/-! The scalar comparison, constants and change of variables used by
the checker. -/
noncomputable section
namespace AppendixE.End.Table.Jet
open Real AppendixE.End.Ref
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

variable {t x y : ℝ} {j k : Jet}

theorem Good.neg (h : j.Good t x) : j.neg.Good t (-x) := by
  simpa only [Int.cast_zero,zero_sub,Jet.neg] using (good_unit 0 t).sub h

theorem Good.decimal (n : ℤ) (t : ℝ) : (Jet.decimal n).Good t ((n:ℝ)/10^8) := by
  change (const _).Good _ _
  convert good_const (n*10^38) t using 1
  push_cast
  norm_num [S]
  ring

theorem Good.check (ht : |t| ≤ 1) (h : j.Good t x) (g : k.Good t y) (hc : j.check k=true) :
    x ≤ y := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
  have hp := ((g.sub h) h₁).lo ht
  have hs : (0:ℝ) ≤ ((k.sub j).lo:ℝ) := by exact_mod_cast of_decide_eq_true h₂
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hs.trans hp) scale_pos')

theorem Good.bigger (ht : |t| ≤ 1) (h : j.Good t x) (g : k.Good t y) :
    (j.bigger k).Good t (max x y) := by
  intro hh
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hh
  rw [max_eq_right (h.check ht g h₂)]
  simpa only [Jet.bigger,grow,Fits,val,add_zero] using g h₁

theorem Good.widen (ht : |t| ≤ 1) (h : j.Good t x) (g : k.Good t (Mid.Mills.approx x)) :
    (j.widen k).Good t (tail x) := by
  apply grow_good g
  intro hv hk
  obtain ⟨hj,h₁⟩ := Bool.and_eq_true_iff.mp hv
  have hp : (-3:ℝ)*S ≤ (j.lo:ℝ) := by exact_mod_cast of_decide_eq_true h₁
  have hn := le_of_mul_le_mul_right (hp.trans ((h hj).lo ht)) scale_pos'
  obtain ⟨hl,hu⟩ := Mid.Mills.ratio hn
  have hx : 0 ≤ tail x := MeasureTheory.measureReal_nonneg
  have hs : |tail x-Mid.Mills.approx x| *10^7 ≤ Mid.Mills.approx x := by
    rw [←abs_of_pos (by norm_num : (0:ℝ) < 10^7),←abs_mul,abs_le]
    constructor <;> linarith only [hl,hu,hx]
  have hm := ceil_bound k.mag (10^7) (by norm_num)
  rw [Int.cast_pow,Int.cast_ofNat] at hm
  rw [abs_mul,abs_of_pos scale_pos',Int.cast_add,Int.cast_one]
  linarith only [mul_le_mul_of_nonneg_right hs scale_pos'.le, (abs_le.mp ((g hk).mag ht)).2,hm]

theorem pi_sound (t : ℝ) : pi0.Good t π := by
  intro _
  norm_num [Fits,val,pi0,S,abs_le]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem phi_sound (t : ℝ) : phi0.Good t (AppendixA.phi 0) := by
  have h₁ : 2.506628274631000 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith only [pi_gt_d20])
  have h₂ : √(2*π) ≤ 2.506628274631001 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d20]⟩
  have h₃ : 0.398942280401431 ≤ AppendixA.phi 0 := by
    unfold AppendixA.phi
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,le_div_iff₀ (by positivity)]
    linarith only [h₂]
  have h₄ : AppendixA.phi 0 ≤ 0.398942280401433 := by
    unfold AppendixA.phi
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,div_le_iff₀ (by positivity)]
    linarith only [h₁]
  intro _
  norm_num [Fits,val,phi0,S,abs_le]
  constructor <;> linarith only [h₃,h₄]

theorem zone_sound (a b : ℤ) (t : ℝ) :
    (zone a b).Good t (((a:ℝ)+b)/2000000+((b:ℝ)-a)/2000000*t) := by
  intro _
  norm_num [Fits,val,zone,S]
  ring

#print axioms Good.widen
#print axioms phi_sound
end AppendixE.End.Table.Jet
