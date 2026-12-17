import EFitMean
import EPackGrid

/-! Fixed denominator arithmetic on a signed Chebyshev grid.
The coefficient size Pack.wt is four times the sum of absolute values.
An error R is measured in units of 1/D. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set Sign
open Pack (wt rowWt)
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

def Holds (D : ℤ) (p : Grid) (R : ℤ) (x y a : ℝ) :=
  Close a (value p D x y) ((R:ℝ)/D)
def total₄ (p : Grid) (R : ℤ) := wt p+4*R

variable {D R S T : ℤ} {x y a b : ℝ} {p q t : Grid}

theorem wt_row (c : Z) : rowWt c=4*(Exact.norm c:ℤ) := by
  induction c with
  | nil => simp [rowWt,Exact.norm]
  | cons v c ih =>
    rw [rowWt,ih]
    simp only [Exact.norm,List.map_cons,List.sum_cons,Nat.cast_add,Int.natCast_natAbs]
    ring

theorem wt_eq (p : Grid) : wt p=4*(Exact.tailError p []:ℤ) := by
  induction p with
  | nil => simp [wt,Exact.tailError]
  | cons v c ih =>
    rw [wt,wt_row,ih,Exact.tailError,Nat.cast_add];ring

theorem wt_pos (p : Grid) : 0 ≤ wt p := by rw [wt_eq];positivity

theorem size_eq (p : Grid) (D : ℤ) : size p D = (wt p:ℝ)/(4*D) := by
  rw [wt_eq,size]
  push_cast
  ring

theorem value_bound (hD : 0 < D) (p : Grid) (x y : ℝ) :
    |value p D x y| ≤ (wt p:ℝ)/(4*D) := by
  rw [←size_eq]
  exact norm (by exact_mod_cast hD) p x y

theorem Holds.radius (ha : Holds D p R x y a) (hD : 0 < D) : 0 ≤ R := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hh := Close.nonneg ha
  rw [le_div_iff₀ hd,zero_mul] at hh
  exact_mod_cast hh

theorem Holds.total_pos (ha : Holds D p R x y a) (hD : 0 < D) : 0 ≤ total₄ p R :=
  add_nonneg (wt_pos p) (mul_nonneg (by norm_num) (ha.radius hD))

theorem Holds.bound (ha : Holds D p R x y a) (hD : 0 < D) :
    |a| ≤ (total₄ p R:ℝ)/(4*D) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  apply (Close.bound ha (value_bound hD p x y)).trans_eq
  unfold total₄;push_cast;field_simp

theorem Holds.mono (ha : Holds D p R x y a) (hD : 0 < D) (h : R ≤ T) : Holds D p T x y a :=
  Close.mono ha (div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast hD.le))

theorem Holds.exact (p : Grid) (D : ℤ) (x y : ℝ) : Holds D p 0 x y (value p D x y) := by
  simp only [Holds,Close,sub_self,abs_zero,Int.cast_zero,zero_div,le_refl]

theorem recenter (hD : 0 < D) (ha : Holds D p R x y a)
    (h : 4*R+(wt (p):ℤ) ≤ 4*T) : |a| ≤ (T:ℝ)/D := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  apply (ha.bound hD).trans
  rw [show (T:ℝ)/D=4*T/(4*D) by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold total₄;rw [add_comm]
  exact_mod_cast h

theorem holds_error (hD : 0 < D)
    (ht : |surface x y 0 p-surface x y 0 q| ≤ (T:ℝ)) :
    Close (value p D x y) (value q D x y) ((T:ℝ)/D) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  rw [Close,value,value,←sub_div,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right ht hd.le

theorem Holds.change (ha : Holds D p R x y a) (hD : 0 < D)
    (h : R+(Exact.tailError p q:ℤ) ≤ T) : Holds D q T x y a := by
  have hs := Exact.tail_bound x y 0 p q
  have hu : Close (value p D x y) (value q D x y) (((Exact.tailError p q:ℤ):ℝ)/D) :=
    holds_error hD (by simpa using hs)
  apply (Close.trans ha hu).mono
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast hD.le)

theorem product_error (hD : 0 < D) {E : ℤ}
    (h : |4*surface x y 0 p*surface x y 0 q-(4*(D:ℝ))*surface x y 0 t| ≤ E/4) :
    Close (value p D x y*value q D x y) (value t D x y) ((E:ℝ)/(16*D^2)) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  unfold Close value
  rw [show surface x y 0 p/D*(surface x y 0 q/D)-surface x y 0 t/D=
    (4*surface x y 0 p*surface x y 0 q-4*D*surface x y 0 t)/(4*D^2)
    by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ)<4*D^2)]
  apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ)≤4*D^2)).trans_eq
  field_simp;ring

theorem Holds.product (ha : Holds D p R x y a) (hb : Holds D q S x y b)
    (hD : 0 < D) {E : ℤ}
    (h : |4*surface x y 0 p*surface x y 0 q-(4*(D:ℝ))*surface x y 0 t| ≤ E/4)
    (ht : 4*R*total₄ q S+4*S*wt p+E ≤ 16*D*T) : Holds D t T x y (a*b) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  apply (Close.product ha hb (value_bound hD p x y) (hb.bound hD) (product_error hD h)).mono
  have hi : (4:ℝ)*R*total₄ q S+4*S*wt p+E ≤ 16*D*T := by exact_mod_cast ht
  field_simp
  linarith only [hi]

#print axioms Holds.product
#print axioms Holds.change
end AppendixE.Fit.Ball
