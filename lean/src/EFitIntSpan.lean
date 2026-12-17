import EFitIntResidual
import EFitPositive

/-! Integer inequalities for the two methods of bounding sign and
the square-root trial. The positive-mean argument is made for the
approximating polynomial, so no regularity of a is assumed. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set Sign
open Pack (wt)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7800

variable {D R S T E M : ℤ} {x y a b : ℝ} {p q t e : Grid} {base m n : ℕ}

def swing (p : Grid) : ℤ := Exact.tailError p [[head p]]
def lower (p : Grid) (R : ℤ) : ℤ := head p-(R+swing p)

theorem Holds.span (ha : Holds D p R x y a) (hD : 0 < D) :
    Close a ((head p:ℝ)/D) (((R+swing p:ℤ):ℝ)/D) := by
  have hh := ha.change (q:=[[head p]]) (T:=R+swing p) hD le_rfl
  simpa only [Holds,value,surface,series,Cheb.zero,mul_one,add_zero] using hh

theorem Holds.floor (ha : Holds D p R x y a) (hD : 0 < D) (hm : M ≤ lower p R) :
    (M:ℝ)/D ≤ a := by
  apply le_trans _ (ha.span hD).lower
  rw [←sub_div]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hD.le)
  unfold lower at hm
  exact_mod_cast hm

theorem Holds.span_positive (ha : Holds D p R x y a) (hD : 0 < D) (hm : 0 < lower p R) :
    0 < a :=
  (div_pos (by exact_mod_cast hm : (0:ℝ)<lower p R) (by exact_mod_cast hD)).trans_le
    (ha.floor hD le_rfl)

theorem Holds.witness_pos (ha : Holds D p R x y a) (hD : 0 < D)
    (hc : 0 < head p) (h : Pack.Check base m n p q [[D]] e (4*D))
    (he : budget p q e R 0 ≤ E) (hu : E < fine D) : Positive (value q D) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hi : budget p q e 0 0 ≤ E := by
    apply le_trans _ he
    have hj := mul_nonneg (mul_nonneg (by norm_num : (0:ℤ)≤4) (ha.radius hD)) (wt_pos q)
    simpa only [budget,total₄,mul_zero,add_zero,zero_mul] using
      add_le_add_left hj (wt e)
  exact (residual_sign hc hd (lt_unit hD hu) (q:=value q D)
    (fun u _ v _ => (Holds.exact p D u v).slack (Holds.exact q D u v) hD h hi)).2

theorem Holds.positive (ha : Holds D p R x y a) (hD : 0 < D)
    (hx : x ∈ unit) (hy : y ∈ unit)
    (hc : 0 < head p) (h : Pack.Check base m n p q [[D]] e (4*D))
    (he : budget p q e R 0 ≤ E) (hu : E < fine D) : 0 < a :=
  (ha.slack (Holds.exact q D x y) hD h he).pos (lt_unit hD hu)
    (ha.witness_pos hD hc h he hu x hx y hy)

theorem Holds.slack_floor (ha : Holds D p R x y a) (hD : 0 < D)
    (hx : x ∈ unit) (hy : y ∈ unit)
    (hc : 0 < head p) (h : Pack.Check base m n p q [[D]] e (4*D))
    (he : budget p q e R 0 ≤ E) (hu : E < fine D) (hm : 4*M*wt q ≤ fine D-E) :
    (M:ℝ)/D ≤ a := by
  have hp := ha.positive hD hx hy hc h he hu
  have hr := (ha.slack (Holds.exact q D x y) hD h he).symm.lower
  have hn := (le_abs_self _).trans (value_bound hD q x y)
  have hq := (ha.witness_pos hD hc h he hu x hx y hy).trans_le hn
  apply le_of_mul_le_mul_right _ hq
  apply le_trans _ (hr.trans (mul_le_mul_of_nonneg_left hn hp.le))
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hi : 4*(M:ℝ)*wt q ≤ 16*(D:ℝ)^2-E := by unfold fine at hm;exact_mod_cast hm
  unfold fine;push_cast;field_simp
  linarith only [hi]

#print axioms Holds.floor
#print axioms Holds.positive
#print axioms Holds.slack_floor
end AppendixE.Fit.Ball
