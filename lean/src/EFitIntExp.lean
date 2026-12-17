import EFitIntRoot
import EFitBallExp

/-! The exponential Taylor allowance, rational constants, and changes
of coefficient scale each reduce to a signed integer comparison. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set Sign
open Pack (wt)
set_option maxHeartbeats 3000000
set_option maxRecDepth 7800

variable {D R S T E M U : ℤ} {x y a b : ℝ} {p q t e : Grid} {base m n : ℕ}

theorem Holds.rational (hD : 0 < D) {u v L : ℤ} (hv : 0 < v)
    (h : |u*D-L*v| ≤ R*v) :
    Holds D [[L]] R x y ((u:ℝ)/v) := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  apply Holds.constant hD
  rw [show (u:ℝ)/v*D-L=(u*D-L*v)/v by field_simp,abs_div,abs_of_pos hv',div_le_iff₀ hv']
  exact_mod_cast h

theorem Holds.xcoord (hD : 0 < D) (hx : x ∈ unit) (y : ℝ) :
    Holds D [[0,D]] 0 x y x := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  simp [Holds,Close,value,surface,series,Cheb.one hx,hd.ne']

theorem Holds.ycoord (hD : 0 < D) (x : ℝ) (hy : y ∈ unit) :
    Holds D [[],[D]] 0 x y y := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  simp [Holds,Close,value,surface,series,Cheb.one hy,hd.ne']

theorem Holds.rebase (ha : Holds D p R x y a) (hD : 0 < D) (hE : 0 < E)
    (h : R*E+(Exact.tailError (scale E p) (scale D q):ℤ) ≤ T*D) :
    Holds E q T x y a := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have he : (0:ℝ)<E := by exact_mod_cast hE
  have hr : Holds (D*E) (scale E p) (R*E) x y a := by
    unfold Holds Close value at ha ⊢
    rw [surface_scale,Int.cast_mul,Int.cast_mul,mul_comm (E:ℝ),
      mul_div_mul_right _ _ he.ne',mul_div_mul_right _ _ he.ne']
    exact ha
  have hh := hr.change (by positivity) h
  unfold Holds Close value at hh ⊢
  rw [surface_scale,Int.cast_mul,Int.cast_mul,mul_comm (T:ℝ),
    mul_div_mul_left _ _ hd.ne',mul_div_mul_left _ _ hd.ne'] at hh
  exact hh

theorem Holds.exp_small (ha : Holds D p R x y a)
    (hb : Holds D q S x y (horner a)) (hD : 0 < D)
    (hu : 4*R+wt p ≤ 4*U) (hk : U ≤ D)
    (he : 3*U^21 ≤ (T-S)*D^20*((21:ℕ).factorial:ℤ)) :
    Holds D q T x y (Real.exp a) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hh := exp_error (recenter hD ha hu) ((div_le_one hd).mpr (by exact_mod_cast hk)) hb
  apply hh.mono
  rw [add_comm,←le_sub_iff_add_le,←sub_div]
  have hi : (3:ℝ)*U^21 ≤ (T-(S:ℝ))*(D:ℝ)^20*((21:ℕ).factorial:ℝ) := by exact_mod_cast he
  unfold expense;field_simp
  linarith only [hi]

theorem Holds.exp_compose {N : ℕ} {c : ℝ}
    (ha : Holds D p R x y (Real.exp ((a-c)/N)))
    (hN : 0 < N)
    (h : ∀ u, Holds D p R x y u → Holds D q S x y (u^N*Real.exp c)) :
    Holds D q S x y (Real.exp a) := by
  rw [exp_scale hN a c]
  exact h _ ha

#print axioms Holds.rebase
#print axioms Holds.exp_small
#print axioms Holds.exp_compose
end AppendixE.Fit.Ball
