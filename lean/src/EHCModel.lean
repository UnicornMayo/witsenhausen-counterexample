import EHCVerified
import EFitLoop

/-! Conversion of an exact dyadic interval to a scalar polynomial
ball, and the degree-76 heat fold for each of the six derivatives. -/
noncomputable section
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open Fit Fit.Loop Thermal

def R.midpoint (a : R) (S : ℤ) := (a.lo+a.hi)*S/(2*D)
def R.radius (a : R) (S : ℤ) :=
  max (a.midpoint S-a.lo*S/D) (-(-(a.hi*S)/D)-a.midpoint S)

def R.weight (a : R) (S : ℤ) (m r : ℤ) :=
  (m-r)*D ≤ a.lo*S ∧ a.hi*S ≤ (m+r)*D

theorem R.radius_valid (a : R) (S : ℤ) :
    a.weight S (a.midpoint S) (a.radius S) := by
  have hD := D_pos.le
  constructor
  · have h := le_max_left (a.midpoint S-a.lo*S/D) (-(-(a.hi*S)/D)-a.midpoint S)
    refine le_trans ?_ (Int.ediv_mul_le _ D_pos.ne')
    exact mul_le_mul_of_nonneg_right (by unfold radius;omega) hD
  have h := le_max_right (a.midpoint S-a.lo*S/D) (-(-(a.hi*S)/D)-a.midpoint S)
  have hh := neg_le_neg (Int.ediv_mul_le (-(a.hi*S)) D_pos.ne')
  rw [neg_neg,←neg_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by unfold radius;omega) hD)

theorem Hit.weighted {a : R} {v : ℝ} {S m r : ℤ}
    (h : Hit a v) (hS : 0 < S) (hw : a.weight S m r) :
    |v*(S:ℝ)-(m:ℝ)| ≤ (r:ℝ) := by
  have hs : (0:ℝ)<S := by exact_mod_cast hS
  have h₁ : (m:ℝ)-r ≤ val a.lo*S := by
    rw [val,div_mul_eq_mul_div,le_div_iff₀ D_real]
    exact_mod_cast hw.1
  have h₂ : val a.hi*S ≤ (m:ℝ)+r := by
    rw [val,div_mul_eq_mul_div,div_le_iff₀ D_real]
    exact_mod_cast hw.2
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h.1 hs.le)
  have h₄ := (mul_le_mul_of_nonneg_right h.2 hs.le).trans h₂
  exact abs_le.mpr ⟨by linarith only [h₃],by linarith only [h₄]⟩

theorem Hit.scalar {a : R} {v : ℝ} {S : ℤ} (h : Hit a v) (hS : 0 < S) (x y : ℝ) :
    Ball.Holds S [[a.midpoint S]] (a.radius S) x y v :=
  Ball.Holds.constant hS (h.weighted hS (a.radius_valid S))

def rowValue (t : List R) (i : ℕ) := t[i]?.getD (R.z 0)

theorem Arg.Verified.fold {α : Type*} {C : Relation α} {a : Arg} {t : List R}
    {p q r s : ℕ → α} {k : ℕ} (h : a.Verified t) (hk : k < 6)
    (h₀ : C (s 0) 0)
    (hc : ∀ i ≤ 76, ∀ z, Hit (rowValue t (i+k)) z → C (q i) z)
    (hm : ∀ i ≤ 76, Binary C (p i) (q i) (r i) (· * ·))
    (ha : ∀ i ≤ 76, Binary C (s i) (r i) (s (i+1)) (· + ·)) :
    Fold C p s 76 fun i x => x * center (val a.d) (val a.l) (i+k) :=
  Fold.of_products h₀ (fun i hi => hc i hi _ (h.2 _ (by omega))) hm ha

#print axioms Hit.scalar
#print axioms Arg.Verified.fold
end AppendixE.Series.Numeric
