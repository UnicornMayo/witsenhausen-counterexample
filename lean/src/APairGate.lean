import APairMass
import APairAlgebra
import AGate

noncomputable section
namespace AppendixA.Pair
open Real
set_option maxHeartbeats 1000000

def psi (h : ℝ) := 0.28+5*h/3
def theta (h : ℝ) := 13/15*(1-h^2/2)

theorem tangent_psi {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) :
    1.062*h^2-theta h*h^2*psi h ≤ 0.062*(psi h)^2 := by
  let Z := 24304/383645 + 77252000/63761799*h - 4693/9000*h^2 - 13/18*h^3
  have hz : 0 ≤ Z := by
    unfold Z
    have h2 : h^2 ≤ h := by nlinarith
    linarith only [hh',h2,mul_le_mul_of_nonneg_right h2 hh]
  have hx : 0 ≤ 164441466763/276224400000000 -
      226568659411/382570794000000 * (h-0.277) := by linarith
  have hx' := mul_nonneg (sq_nonneg h) hx
  have hz' := mul_nonneg (sq_nonneg (h - 0.277)) hz
  unfold Z at hz'
  unfold psi theta
  linarith only [hx',hz']

theorem debit {h V P N : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hv : 0 ≤ V)
    (hP : 0 ≤ P+N) (hθ : theta h*h*(P+N) ≤ P-N) (hψ : psi h*V ≤ h) :
    1.062*V^2*(P+N)-V*(P-N) ≤ (1.062-1)*(P+N) := by
  have hψ' : 0 < psi h := by unfold psi; positivity
  have hi : 1.062*V^2-V*theta h*h ≤ (1.062-1) := by
    apply le_of_mul_le_mul_right _ (mul_pos hh hψ')
    linarith only [mul_le_mul_of_nonneg_right hψ (mul_nonneg hh.le hv),
      mul_le_mul_of_nonneg_right (tangent_psi hh.le hh') hv,
      mul_le_mul_of_nonneg_right hψ hψ'.le]
  linarith only [mul_le_mul_of_nonneg_left hθ hv,mul_le_mul_of_nonneg_right hi hP]

theorem slopeD {h q : ℝ} (hh : 0 < h) (hq : 0 ≤ q) (hq' : q ≤ 0.106)
    : theta h*(exp (-q)*cosh h) ≤ 13/15-q/6 := by
  have hc : (1-h^2/2)*cosh h ≤ 1 := by
    linarith [x2bound hh.le,gap4 hh.le,pow_nonneg hh.le 4]
  have he : exp (-q) ≤ 1-q/2 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos q)]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp q) (show 0 ≤ 1-q/2 by linarith),
      mul_le_mul_of_nonneg_left hq' hq]
  unfold theta
  linarith [mul_le_mul_of_nonneg_left hc (exp_pos (-q)).le]

theorem slopeZ {h q D z Δ : ℝ} (hh : 0 < h) (hq : 0 ≤ q) (hs : 15*q ≤ h^2)
    (hD : D = exp (-q)*cosh h) (hz : z = exp (-q)*sinh h)
    (hΔ : Δ = D-1+q) (hΔ' : 0 ≤ Δ) : q*z ≤ (2/15+q/6)*h*Δ := by
  have hc : h*z ≤ (2+h^2/6)*Δ := by
    rw [hz,hΔ,hD]
    linarith only [mul_nonneg (exp_pos (-q)).le (coth hh.le),
      mul_le_mul_of_nonneg_left (add_one_le_exp (-q)) (by positivity : 0 ≤ 2+h^2/6)]
  apply le_of_mul_le_mul_right _ hh
  linarith only [mul_le_mul_of_nonneg_left hc hq,mul_le_mul_of_nonneg_right hs hΔ']

theorem slopeOdd {h q D z Δ : ℝ} (hh : 0 < h) (hq : 0 ≤ q) (hq' : q ≤ 0.106)
    (hs : 15*q ≤ h^2) (hD : D = exp (-q)*cosh h) (hz : z = exp (-q)*sinh h)
    (hΔ : Δ = D-1+q) : 3*(z-h) ≤ h*(Δ-3*q) := by
  have hi : 2*exp (-q) -2+2*q ≤ exp (-q)*h^4/60 := by
    apply le_of_mul_le_mul_right _ (exp_pos q)
    have he : exp (-q)*exp q = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp q) (show 0 ≤ 1-q by linarith),
      mul_self_le_mul_self (by positivity) hs,he,congrArg (fun v => v*h^4) he,sq_nonneg q]
  rw [hΔ,hD,hz]
  linarith only [mul_nonneg (exp_pos (-q)).le (gap5 hh.le),mul_le_mul_of_nonneg_left hi hh.le]

theorem slope_ratio {h t y D Δ z β W : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hy' : 7.5 ≤ y^2)
    (hh : 0 < h) (he : h=t*y) (hh' : h ≤ 1)
    (hD : Δ = D-1+t^2/2) (hw : W=exp (5-y^2)) (hb : 1 < β)
    (hβ : β*(1+W) = coeff t)
    (hl : h^2/2 ≤ Δ)
    (hz : 3*(z-h) ≤ h*(Δ-3*(t^2/2))) :
    psi h*(z-h) ≤ h*(D-β) := by
  have hw' : 0 < W := hw ▸ exp_pos _
  have hu : (1-psi h/3)*(Δ-3*(t^2/2)) ≥ (4.7-16*t)*t^2 - W := by
    have hp : 0 ≤ 1-psi h/3 := by unfold psi; linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub hl (le_refl (3*(t^2/2)))) hp)
    have hh1 := outer_gate ht hy' hy (he ▸ hh')
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at hh1
    rw [hw,he,psi]
    linarith only [hh1]
  have h1 : psi h*(Δ-3*(t^2/2)) ≤ 3*(D-β) := by
    rw [coeff] at hβ
    linarith only [hD,hβ,hu,mul_le_mul_of_nonneg_right hb.le hw'.le]
  linarith only [mul_le_mul_of_nonneg_right h1 hh.le,
    mul_le_mul_of_nonneg_left hz (by unfold psi; positivity : 0 ≤ psi h)]

end AppendixA.Pair
