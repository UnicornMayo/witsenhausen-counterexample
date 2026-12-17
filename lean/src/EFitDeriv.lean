import EFitShape

noncomputable section
namespace AppendixE.Fit.Scalar
open Real Set Pair
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500

def adj (x y B R t : ℝ) := R*t^4 -
  (F₀ (x+y) x + F₁ (x+y) x B*t + F₂ (x+y) x B*t^2+F₃ (x+y) x B*t^3)
def ratio (x y B R t : ℝ) := adj x y B R t / ((y-(2-B)*t)*exp (x*t-B*t^2/2))
def rt (x y B R t : ℝ) := t^3*T x y B R t /
  ((y-(2-B)*t)^2*exp (x*t-B*t^2/2))

theorem dratio (x y B R t : ℝ) (hp : 0 < y-(2-B)*t) :
    HasDerivAt (ratio x y B R) (rt x y B R t) t := by
  have i := hasDerivAt_id' t
  have he := ((i.const_mul x).sub (((i.pow 2).const_mul B).div_const 2)).exp
  have ht := ((i.const_mul (2-B)).const_sub y).mul he
  have ha := ((i.pow 4).const_mul R).sub
    (((((i.const_mul (F₁ (x+y) x B)).const_add (F₀ (x+y) x))).add
      ((i.pow 2).const_mul (F₂ (x+y) x B))).add ((i.pow 3).const_mul (F₃ (x+y) x B)))
  refine (ha.div ht (show (y-(2-B)*t)*exp (x*t-B*t^2/2) ≠ 0 by positivity)).congr_deriv ?_
  norm_num only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold rt
  field_simp
  unfold T W F4 F₀ F₁ F₂ F₃
  ring

variable {x y B R t : ℝ}
theorem offset_pos (hy : 2.12 ≤ y) (hb : B ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 0.39) : 0 < y-(2-B)*t := by
  linarith only [hy,hb.1,mul_le_mul_of_nonneg_left ht (show 0 ≤ 2-B by linarith [hb.2])]

theorem endpoint (hx : 2.12 ≤ x) (hy : 2.12 ≤ y) (hb : B ∈ Icc (0:ℝ) 1)
    (h : Pass x y B R) (ht : t ≤ 0.39) : 0 ≤ residual x y B R t := by
  let p := ratio x y B R
  have h₀ : p 0 = -1 := by
    have hp : 0 < y := by linarith
    simp [p,ratio,adj,F₀,hp.ne']
  have hd (z : ℝ) (hz : z ≤ 0.39) : HasDerivAt p (rt x y B R z) z :=
    dratio x y B R z (offset_pos hy hb hz)
  have hh : -1 ≤ p t := by
    rw [←h₀]
    rcases le_total 0 t with hu | hu
    · have hm : MonotoneOn p (Iic 0.39 ∩ Ici 0) := by
        apply monotoneOn_of_deriv_nonneg ((convex_Iic _).inter (convex_Ici _))
          (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt)
        · exact fun z hz => (hd z (interior_subset hz).1).differentiableAt.differentiableWithinAt
        intro z hz
        have h₁ : z ≤ 0.39 := (interior_subset hz).1
        have h₂ : 0 ≤ z := (interior_subset hz).2
        rw [(hd z h₁).deriv,rt]
        exact div_nonneg (mul_nonneg (pow_nonneg h₂ _) (pass hx hy hb h h₁)) (by positivity)
      exact hm ⟨by norm_num,mem_Ici.mpr le_rfl⟩ ⟨ht,hu⟩ hu
    have hm : AntitoneOn p (Iic 0) := by
      have hd' (z : ℝ) (hz : z ∈ Iic (0:ℝ)) := hd z (le_trans hz (by norm_num))
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
      · exact fun z hz => (hd' z (interior_subset hz)).differentiableAt.differentiableWithinAt
      intro z hz
      have h₁ : z ≤ 0 := mem_Iic.mp (interior_subset hz)
      rw [(hd' z h₁).deriv,rt]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by rw [show z^3=z*z^2 by ring]; exact mul_nonpos_of_nonpos_of_nonneg h₁ (sq_nonneg _))
        (pass hx hy hb h (h₁.trans (by norm_num)))) (by positivity)
    exact hm hu (mem_Iic.mpr le_rfl) hu
  have hp := offset_pos hy hb ht
  unfold p ratio at hh
  rw [le_div_iff₀ (by positivity)] at hh
  unfold adj at hh
  unfold residual val
  rw [add_sub_cancel_left]
  linarith only [hh]

#print axioms endpoint
end AppendixE.Fit.Scalar
