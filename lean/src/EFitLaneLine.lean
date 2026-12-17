import EFitLaneEngine
import EHCSource

/-! Verification of an individual nominal reference field. Its
argument is an affine function of one Chebyshev coordinate.
The packed table check can be broken up field by field. -/
noncomputable section
namespace AppendixE.Lane
open Sign Fit.Code
set_option maxHeartbeats 3300000
set_option maxRecDepth 10500

structure Line where
  center : ℤ
  width : ℤ
  p : Z
  error : ℤ

def signedCode (c : ℤ) : Expr := if c < 0 then -nat c.natAbs else nat c.natAbs
def Line.arg (L : Line) (F : Format) : Expr :=
  signedCode L.center / nat (2^F.k) + nat L.width.toNat / nat (2^F.k) * X

def Special.direct (F : Format) (pick : Model → Model → ℕ) : Special :=
  ⟨fun _ _ => none,fun i a b => F.heatAt (pick a b) i a b⟩

def Line.check (L : Line) (F : Format) (g : Guides) (pick : Model → Model → ℕ) (i : Field) :=
  F.near (F.run g (Special.direct F pick) (reference (L.arg F) i)) [L.p] L.error

def Line.Valid (L : Line) (k : ℕ) (i : Field) :=
  ∀ x ∈ Fit.Ball.unit,
    |i.get ((L.center:ℝ)/2^k+(L.width:ℝ)/2^k*x)*2^k-4*series x 0 L.p| ≤ L.error

variable {F : Format} {g : Guides} {pick : Model → Model → ℕ}
  {x y : ℝ} {L : Line} {i : Field}

theorem Special.direct_safe (F : Format) (pick : Model → Model → ℕ) (x y : ℝ) :
    (Special.direct F pick).Safe F x y :=
  ⟨fun _ _ _ _ => Format.Valid.fail,fun _ _ _ _ hd _ hl => hd.heatAt hl _ _⟩

theorem signedCode_eval (c : ℤ) (x y : ℝ) : eval x y (signedCode c) = (c:ℝ) := by
  have hh : (c.natAbs:ℝ) = |(c:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [signedCode];split
  next h => rw [neg_eval,nat_eval,hh,abs_of_neg (by exact_mod_cast h),neg_neg]
  next h => rw [nat_eval,hh,abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]

theorem Line.arg_eval (hw : 0 < L.width) (F : Format) (x y : ℝ) :
    eval x y (L.arg F)=(L.center:ℝ)/2^F.k+(L.width:ℝ)/2^F.k*x := by
  have he : (L.width.toNat:ℝ)=(L.width:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw.le
  simp [arg,signedCode_eval,he]

theorem Line.checked (hw : 0 < L.width) (h : L.check F g pick i) :
    L.Valid F.k i := by
  intro u hu
  have hh := F.run_valid hu (by exact ⟨by norm_num,by norm_num⟩ : (0:ℝ) ∈ Fit.Ball.unit)
    (Special.direct_safe F pick _ _) g (reference (L.arg F) i)
  rw [reference_real,Line.arg_eval hw] at hh
  simpa only [Format.D,Int.cast_pow,Int.cast_ofNat,surface,Cheb.zero,mul_one,add_zero] using
    hh.near (q:=[L.p]) (r:=L.error) h

#print axioms Line.checked
end AppendixE.Lane
