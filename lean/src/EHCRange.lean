import ELaneOps
import EHCScaled

/-! A constant interval acts on a packed model by one integer
multiplication, a binary shift and a radius allowance. No convolution. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Loop Series.Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

def Format.interval (F : Format) (U : R) : Model :=
  if |U.midpoint F.D| < cap F.w then some (F.enclosure U) else none

def Format.scaleRange (F : Format) (U : R) (a : Model) : Model :=
  match a with
  | none => none
  | some p =>
    let r := -((-(U.radius F.D*F.full p))/F.D)
    Format.extend (F.coef (U.midpoint F.D) F.k a) r

variable {F : Format} {x y s t : ℝ} {U : R} {a : Model}

theorem Format.Valid.interval (h : Hit U s) : F.Valid x y (F.interval U) s := by
  unfold Format.interval
  split
  next hm => exact some.mpr (Format.Holds.enclosure h hm)
  exact fail

theorem Format.Holds.envelope {p : Ball} (h : F.Holds x y p s) :
    |s| * (F.D:ℝ) ≤ (F.full p:ℝ) := by
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast,abs_of_pos hd]
    using h.bound

theorem Format.Valid.scaleRange (ha : F.Valid x y a s) (ht : Hit U t) :
    F.Valid x y (F.scaleRange U a) (t*s) := by
  cases a with
  | none => exact fail
  | some p =>
    let m := U.midpoint F.D
    let r := U.radius F.D
    have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
    have he : |t*(F.D:ℝ)-m| ≤ (r:ℝ) := ht.weighted F.dpos (U.radius_valid F.D)
    have hv := (some.mp ha).envelope
    have hm : F.Valid x y (F.coef m F.k (Option.some p)) ((m:ℝ)/F.D*s) := by
      simpa only [Format.D,Int.cast_pow,Int.cast_ofNat] using ha.coef m F.k
    apply hm.extend
    rw [show t*s-(m:ℝ)/F.D*s=(t*F.D-m)*s/F.D by field_simp,
        abs_div,abs_of_pos hd,div_mul_cancel₀ _ hd.ne',abs_mul]
    rw [←mul_le_mul_iff_left₀ hd, mul_assoc]
    have hh := mul_le_mul he hv (by positivity) ((abs_nonneg _).trans he)
    apply hh.trans
    rw [mul_comm _ (F.D:ℝ)]
    exact_mod_cast ceil_le F.D (r*F.full p) F.dpos

theorem Format.Valid.scaleInterval (ha : F.Valid x y a s) (ht : Hit U t) :
    F.Valid x y (F.scaleRange U a) (s*t) := by
  rw [mul_comm]
  exact ha.scaleRange ht

theorem Format.Valid.multiple (ha : F.Valid x y a s) (g : ℕ) :
    F.Valid x y (F.coef g 0 a) (g*s) := by
  simpa only [pow_zero,Int.cast_natCast,div_one] using ha.coef g 0

#print axioms Format.Valid.scaleInterval
#print axioms Format.Valid.interval
end AppendixE.Lane
