import EFitInt
import EPackCheck

/-! Exact addition, subtraction, rational affine operations and the
single integer convolution check for a rounded product. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Set Sign
open Pack (wt)
set_option maxHeartbeats 2750000
set_option maxRecDepth 8500

variable {D R S T A B C : ℤ} {x y a b : ℝ} {p q t e : Grid}

def scale (A : ℤ) (p : Grid) := p.map (Sign.scale A)
def add : Grid → Grid → Grid
  | [],q => q
  | p,[] => p
  | a::p,b::q => Sign.add a b::add p q

theorem series_scale (A : ℤ) (x : ℝ) (i : ℕ) (p : Z) :
    series x i (Sign.scale A p) = A * series x i p := by
  induction p generalizing i with
  | nil => simp [series,Sign.scale]
  | cons c p ih =>
    change series x i ((A*c)::Sign.scale A p)=_
    rw [series,series,ih,Int.cast_mul];ring

theorem surface_scale (A : ℤ) (x y : ℝ) (i : ℕ) (p : Grid) :
    surface x y i (scale A p) = A*surface x y i p := by
  induction p generalizing i with
  | nil => simp [surface,scale]
  | cons c p ih =>
    change surface x y i (Sign.scale A c::scale A p)=_
    rw [surface,surface,ih,series_scale];ring

theorem series_add (x : ℝ) (i : ℕ) (p q : Z) :
    series x i (Sign.add p q)=series x i p + series x i q := by
  induction p generalizing i q with
  | nil => simp [Sign.add,series]
  | cons a p ih =>
    cases q with
    | nil => simp [Sign.add,series]
    | cons b q => rw [Sign.add,series,ih,series,series,Int.cast_add];ring

theorem surface_add (x y : ℝ) (i : ℕ) (p q : Grid) :
    surface x y i (add p q)=surface x y i p + surface x y i q := by
  induction p generalizing i q with
  | nil => simp [add,surface]
  | cons a p ih =>
    cases q with
    | nil => simp [add,surface]
    | cons b q => rw [add,surface,ih,surface,surface,series_add];ring

theorem Holds.zero (D : ℤ) (x y : ℝ) : Holds D [] 0 x y 0 := by
  simp [Holds,Close,value,surface]

theorem Holds.one (hD : 0 < D) (x y : ℝ) : Holds D [[D]] 0 x y 1 := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  simp [Holds,Close,value,surface,series,hd.ne']

theorem Holds.constant (hD : 0 < D) {L : ℤ} (h : |a*D-L| ≤ (R:ℝ)) :
    Holds D [[L]] R x y a := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  simp only [Holds,Close,value,surface,series,Cheb.zero,mul_one,add_zero]
  rw [show a-(L:ℝ)/D=(a*D-L)/D by field_simp,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right h hd.le

theorem Holds.add (ha : Holds D p R x y a) (hb : Holds D q S x y b) :
    Holds D (Ball.add p q) (R+S) x y (a+b) := by
  unfold Holds value
  rw [surface_add,add_div,Int.cast_add,add_div]
  exact Close.add ha hb

theorem Holds.neg (ha : Holds D p R x y a) : Holds D (scale (-1) p) R x y (-a) := by
  unfold Holds value
  rw [surface_scale,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div]
  exact Close.neg ha

theorem Holds.sub (ha : Holds D p R x y a) (hb : Holds D q S x y b) :
    Holds D (Ball.add p (scale (-1) q)) (R+S) x y (a-b) := ha.add hb.neg

theorem Holds.smul (ha : Holds D p R x y a) (A : ℤ) :
    Holds D (scale A p) (|A| * R) x y (A*a) := by
  unfold Holds value
  rw [surface_scale,mul_div_assoc,Int.cast_mul,Int.cast_abs,mul_div_assoc]
  exact Close.scale ha A

theorem Holds.div_exact (ha : Holds D (scale C p) R x y a) (hD : 0 < D) (hc : C ≠ 0)
    (h : R ≤ |C| * T) : Holds D p T x y (a/C) := by
  have hc' : (C:ℝ) ≠ 0 := by exact_mod_cast hc
  have hu := ha.mono hD h
  unfold Holds Close value at hu ⊢
  rw [surface_scale,mul_div_assoc,Int.cast_mul,Int.cast_abs,mul_div_assoc] at hu
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hc')
  rw [←abs_mul,mul_sub,mul_div_cancel₀ _ hc']
  exact hu

def discrepancy (p q t : Grid) (A B C : ℤ) : ℤ :=
  Exact.tailError (add (scale A p) (scale B q)) (scale C t)

theorem Holds.linear (ha : Holds D p R x y a) (hb : Holds D q S x y b)
    (hD : 0 < D) (hc : C ≠ 0)
    (h : |A| * R+|B| * S+discrepancy p q t A B C ≤ |C| * T) :
    Holds D t T x y ((A*a+B*b)/C) := by
  apply Holds.div_exact (R:=|A| * R+|B| * S+discrepancy p q t A B C) _ hD hc h
  exact ((ha.smul A).add (hb.smul B)).change hD le_rfl

theorem Holds.packed (ha : Holds D p R x y a) (hb : Holds D q S x y b)
    (hD : 0 < D) {base m n : ℕ} (h : Pack.Check base m n p q t e (4*D))
    (ht : 4*R*total₄ q S+4*S*wt p+wt e ≤ 16*D*T) :
    Holds D t T x y (a*b) := by
  apply ha.product hb hD _ ht
  simpa only [Int.cast_mul,Int.cast_ofNat] using Pack.check h x y

#print axioms Holds.linear
#print axioms Holds.packed
end AppendixE.Fit.Ball
