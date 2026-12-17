import EFitLaneLine

/-! Sound Chebyshev substitution into a certified univariate reference
field, by the forward three-term recurrence followed by a dot product.
The input, its center and its radius all use the same 2^k scale. -/
noncomputable section
namespace AppendixE.Lane
open Sign Fit.Code
set_option maxHeartbeats 3000000
set_option maxRecDepth 9300

def Format.exactNum (F : Format) (m : ℤ) : Model :=
  if |m| < cap F.w then some (F.constant m 0) else none

def Format.modes (F : Format) (a : Model) : ℕ → Model
  | 0 => F.int 1
  | 1 => a
  | n+2 => F.sub (F.prod (F.coef 2 0 a) (F.modes a (n+1))) (F.modes a n)

def Format.dot (F : Format) (a : Model) : ℕ → Z → Model
  | _, [] => F.int 0
  | j, q::t => F.plus (F.coef (4*q) F.k (F.modes a j)) (F.dot a (j+1) t)

def Format.originShift (F : Format) (a : Model) (L : Line) :=
  F.sub a (F.exactNum L.center)

def Format.substitute (F : Format) (a : Model) (L : Line) : Model :=
  let v := F.originShift a L
  if 0 < L.width ∧ F.check v L.width then
    let t := F.prod (F.rationalNum F.D L.width) v
    Format.extend (F.dot t 0 L.p) L.error
  else none

variable {F : Format} {a : Model} {x y s : ℝ} {L : Line} {i : Field}
theorem Format.Valid.exactNum (m : ℤ) :
    F.Valid x y (F.exactNum m) ((m:ℝ)/2^F.k) := by
  unfold Format.exactNum
  split
  next h => exact some.mpr (Format.Holds.dyadic h)
  exact fail

theorem Format.Valid.modes (ha : F.Valid x y a s) (hs : s ∈ Fit.Ball.unit) (i : ℕ) :
    F.Valid x y (F.modes a i) (Cheb.T i s) := by
  rw [←Fit.Ball.mode_eq hs]
  induction i using Nat.twoStepInduction with
  | zero => rw [Format.modes,Fit.Ball.mode];exact one
  | one => rw [Format.modes,Fit.Ball.mode];exact ha
  | more n ih₀ ih₁ =>
    rw [Format.modes,Fit.Ball.mode]
    have hh := (((ha.coef 2 0).prod ih₁).sub ih₀)
    simpa only [Int.cast_ofNat,pow_zero,div_one] using hh

theorem Format.Valid.dot (ha : F.Valid x y a s) (hs : s ∈ Fit.Ball.unit) (j : ℕ) (p : Z) :
    F.Valid x y (F.dot a j p) (4*series s j p/2^F.k) := by
  induction p generalizing j with
  | nil =>
    simpa only [Format.dot,series,mul_zero,zero_div,Int.cast_zero] using
      (Format.Valid.int (F:=F) (x:=x) (y:=y) 0)
  | cons q p ih =>
    rw [Format.dot,series]
    have hh := ((ha.modes hs j).coef (4*q) F.k).plus (ih (j+1))
    rw [Int.cast_mul,Int.cast_ofNat] at hh
    convert hh using 1
    ring

theorem Format.Valid.originShift (ha : F.Valid x y a s) (L : Line) :
    F.Valid x y (F.originShift a L) (s-L.center/2^F.k) :=
  ha.sub (exactNum _)

theorem Format.Valid.substitute (ha : F.Valid x y a s) (hL : L.Valid F.k i) :
    F.Valid x y (F.substitute a L) (i.get s) := by
  unfold Format.substitute
  dsimp only
  split
  next h =>
    have hd : (F.D:ℝ)=2^F.k := by simp [Format.D]
    have hw : (0:ℝ)<L.width := by exact_mod_cast h.1
    let t := (F.D:ℝ)/L.width*(s-(L.center:ℝ)/2^F.k)
    have ht : t ∈ Fit.Ball.unit := by
      apply abs_le.mp
      have hh := (ha.originShift L).bound h.2
      have hd' : (0:ℝ)<F.D := by exact_mod_cast F.dpos
      unfold t
      rw [abs_mul,abs_of_pos (div_pos hd' hw)]
      exact (mul_le_mul_of_nonneg_left hh (div_pos hd' hw).le).trans_eq (by field_simp)
    have h := (Format.Valid.rationalNum F.D h.1).prod (ha.originShift L)
    apply (h.dot ht 0 L.p).extend
    have hh := hL t ht
    have he : L.center/2^F.k+(L.width:ℝ)/2^F.k*t=s := by
      unfold t;rw [hd];field_simp;ring
    rw [he] at hh
    rw [hd,←abs_of_pos (by positivity : (0:ℝ)<2^F.k),←abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^F.k),
      sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^F.k ≠ 0)]
    simpa only [t,hd] using hh
  exact fail

#print axioms Format.Valid.dot
#print axioms Format.Valid.substitute
end AppendixE.Lane
