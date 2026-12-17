import EFitIntOps

/-! One packed check controls a complete reciprocal or logarithm
residual. Error numerators are kept on the finer scale 16*D².
There is no intermediate rounding of the residual to 1/D. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set Sign
open Pack (wt)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7800

variable {D R S T E : ℤ} {x y a b : ℝ} {p q t e : Grid} {base m n : ℕ}

def fine (D : ℤ) := 16*D^2
def budget (p q e : Grid) (R S : ℤ) := 4*R*total₄ q S+4*S*wt p+wt e

theorem fine_pos (hD : 0 < D) : 0 < fine D := by unfold fine;positivity

theorem Holds.tight (ha : Holds D p R x y a) (hb : Holds D q S x y b)
    (hD : 0 < D) (h : Pack.Check base m n p q t e (4*D))
    (he : budget p q e R S ≤ E) :
    Close (a*b) (value t D x y) ((E:ℝ)/fine D) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hh := Pack.check h x y
  push_cast at hh
  apply (Close.product ha hb (value_bound hD p x y) (hb.bound hD) (product_error hD hh)).mono
  unfold budget at he
  have hi : 4*(R:ℝ)*total₄ q S+4*S*wt p+wt e ≤ E := by exact_mod_cast he
  unfold fine;push_cast;field_simp
  linarith only [hi]

theorem Holds.slack (ha : Holds D p R x y a) (hb : Holds D q S x y b)
    (hD : 0 < D) (h : Pack.Check base m n p q [[D]] e (4*D))
    (he : budget p q e R S ≤ E) :
    Close 1 (a*b) ((E:ℝ)/fine D) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  simpa [value,surface,series,hd.ne'] using (ha.tight hb hD h he).symm

theorem lt_unit (hD : 0 < D) (h : E < fine D) : (E:ℝ)/fine D < 1 :=
  (div_lt_one (by exact_mod_cast fine_pos hD)).mpr (by exact_mod_cast h)

theorem Holds.inv (ha : Holds D p R x y a) (hD : 0 < D)
    (h : Pack.Check base m n p q [[D]] e (4*D))
    (he : budget p q e R 0 ≤ E) (hu : E < fine D)
    (ht : E*wt q ≤ 4*T*(fine D-E)) :
    Holds D q T x y a⁻¹ := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hf : (0:ℝ)<fine D := by exact_mod_cast fine_pos hD
  have hr := lt_unit hD hu
  have hh := ha.slack (Holds.exact q D x y) hD h he
  apply (hh.inv hr (value_bound hD q x y)).mono
  have hi : (E:ℝ)*wt q ≤ 4*T*((fine D:ℝ)-E) := by exact_mod_cast ht
  rw [div_le_iff₀ (sub_pos.mpr hr)]
  field_simp
  linarith only [hi]

theorem Holds.log (ha : Holds D p R x y a) (hb : Holds D q S x y (exp (-value t D x y)))
    (hD : 0 < D) (h : Pack.Check base m n p q [[D]] e (4*D))
    (he : budget p q e R S ≤ E) (hu : E < fine D)
    (ht : E*D ≤ T*(fine D-E)) :
    Holds D t T x y (Real.log a) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hf : (0:ℝ)<fine D := by exact_mod_cast fine_pos hD
  have hr := lt_unit hD hu
  have hh := ha.slack hb hD h he
  apply (hh.log hr).mono
  have hi : (E:ℝ)*D ≤ T*((fine D:ℝ)-E) := by exact_mod_cast ht
  rw [div_le_iff₀ (sub_pos.mpr hr)]
  field_simp
  linarith only [hi]

#print axioms Holds.inv
#print axioms Holds.log
end AppendixE.Fit.Ball
