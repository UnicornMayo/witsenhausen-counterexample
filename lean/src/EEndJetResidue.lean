import EEndJetExp

/-! Inverse operations certified through their residuals. -/
noncomputable section
namespace AppendixE.End.Table
open Real
set_option maxHeartbeats 2800000

def Guess.real (g : Guess) (t : ℝ) := g.jet.val t/S

theorem guess (g : Guess) (t : ℝ) : g.jet.Good t (g.real t) := by
  have h := Jet.good_mid g.jet t
  exact h

namespace Jet
variable {x y z t : ℝ} {j k : Jet}

theorem residual_good (ht : |t| ≤ 1) (hj : j.Good t x) (hk : k.Good t y) (g : Guess) (d : ℤ)
    (h : j.Fits t x → k.Fits t y → 0 < (d:ℝ) → |z-g.real t| * d ≤ |(x-y)*S|) :
    (byResidual j k g.jet d).Good t z := by
  apply grow_good (guess g t)
  intro hp _
  obtain ⟨hv,hd⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hv
  have hd' : 0 < d := of_decide_eq_true hd
  have hd'' : 0 < (d:ℝ) := by exact_mod_cast hd'
  have ha := (hj.sub hk) hv
  apply le_of_mul_le_mul_right _ hd''
  have hb := mul_le_mul_of_nonneg_right ((h (hj h₁) (hk h₂) hd'').trans (ha.mag ht)) scale_pos'.le
  have hh := ceil_bound ((j.sub k).mag*S) d hd'
  rw [Int.cast_mul] at hh
  rw [abs_mul,abs_of_pos scale_pos',Int.cast_add,Int.cast_one]
  linarith only [hb,hh]

theorem Good.log (ht : |t| ≤ 1) (h : j.Good t x) (g : Guess) :
    (j.log g).Good t (Real.log x) := by
  apply residual_good ht h ((guess g t).exp ht)
  intro hx he hd
  let l : ℝ := (min j.lo g.jet.exp.lo : ℤ)
  have hl : l ≤ x*S := le_trans (Int.cast_le.mpr (min_le_left _ _)) (hx.lo ht)
  have hv : l ≤ Real.exp (g.real t)*S :=
    le_trans (Int.cast_le.mpr (min_le_right _ _)) (he.lo ht)
  have hx' : 0 < x := pos_of_mul_pos_left (hd.trans_le hl) scale_pos'.le
  rw [abs_mul,abs_of_pos scale_pos']
  have alg (a b c : ℝ) (hc : c ≤ Real.exp b*S) (hab : b ≤ a) :
      (a-b)*c ≤ (Real.exp a-Real.exp b)*S := by
    have hw := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
    rw [←exp_add,sub_add_cancel] at hw
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right hw scale_pos'.le]
  rcases _root_.le_total (g.real t) (Real.log x) with ha|ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    apply le_trans (alg _ _ l hv ha)
    rw [Real.exp_log hx']
    exact mul_le_mul_of_nonneg_right (le_abs_self _) scale_pos'.le
  rw [abs_of_nonpos (sub_nonpos.mpr ha),neg_sub]
  have hh := alg _ _ l (by rw [Real.exp_log hx'];exact hl) ha
  rw [Real.exp_log hx'] at hh
  rw [abs_sub_comm x]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) scale_pos'.le)

theorem Good.sqrt (ht : |t| ≤ 1) (h : j.Good t x) : j.sqrt.Good t (√x) := by
  intro hs
  obtain ⟨hp,hp'⟩ := Bool.and_eq_true_iff.mp hs
  have hv : (byResidual j j.rootModel.jet.sq j.rootModel.jet j.rootModel.jet.lo).Good t (√x) := by
    apply residual_good ht h ((guess j.rootModel t).sq ht)
    intro hx _ hd
    have hl : (0:ℝ) ≤ (j.lo:ℝ) := by exact_mod_cast of_decide_eq_true hp'
    have hn := nonneg_of_mul_nonneg_left (hl.trans (hx.lo ht)) scale_pos'
    have hm := ((guess j.rootModel t) rfl).lo ht
    have hh : (j.rootModel.jet.lo:ℝ) ≤ |(√x+j.rootModel.real t)*S| :=
      le_trans (by linarith only [hm,mul_nonneg (sqrt_nonneg x) scale_pos'.le]) (le_abs_self _)
    apply le_trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    rw [←abs_mul,←mul_assoc,mul_comm (√x-_) (√x+_),←sq_sub_sq,sq_sqrt hn]
  simpa only [Fits,Jet.sqrt,grow,val,add_zero] using hv hp

#print axioms Good.sqrt
#print axioms Good.log
end Jet
end AppendixE.End.Table
