import EFitIntSpan

/-! The root residual inequality r ≤ t(2m−t), 0≤t≤m,
compares a proposed radius to the exact solution without having
to compute a radical as part of the certificate. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set Sign
open Pack (wt)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7800

variable {D R S T E M : ℤ} {x y a b : ℝ} {p q t e v w : Grid} {base m n : ℕ}

theorem Close.root {q m t r : ℝ} (h : Close a (q^2) r)
    (ht : 0 ≤ t) (hl : t ≤ m) (hq : m ≤ q) (he : r ≤ t*(2*m-t)) :
    Close (√a) q t := by
  have hq₀ := ht.trans (hl.trans hq)
  have hap : q-t ≤ √a := Real.le_sqrt_of_sq_le (by
    linarith only [mul_le_mul_of_nonneg_right hq ht, he, h.lower])
  have ham : √a ≤ q+t := Real.sqrt_le_iff.mpr ⟨add_nonneg hq₀ ht,by
    linarith only [mul_le_mul_of_nonneg_right hq ht, he, h.upper,sq_nonneg t]⟩
  rw [Close,abs_le]
  constructor <;> linarith only [hap,ham]

theorem Holds.root (ha : Holds D p R x y a) (hD : 0 < D)
    (h : Pack.Check base m n q q p e (4*D))
    (ht : 0 ≤ T) (hl : T ≤ M) (hq : (M:ℝ)/D ≤ value q D x y)
    (he : 16*D*R+wt e ≤ 16*T*(2*M-T)) :
    Holds D q T x y (√a) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have h₀ := Holds.exact q D x y
  have hh := (h₀.tight h₀ hD h (E:=wt e) (by simp [budget])).symm
  rw [←sq] at hh
  apply (Close.trans ha hh).root (div_nonneg (by exact_mod_cast ht) hd.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast hl) hd.le) hq
  have hi : 16*(D:ℝ)*R+wt e ≤ 16*T*(2*M-(T:ℝ)) := by exact_mod_cast he
  unfold fine;push_cast;field_simp
  linarith only [hi]

theorem Holds.sqrt_span (ha : Holds D p R x y a) (hD : 0 < D)
    (h : Pack.Check base m n q q p e (4*D))
    (ht : 0 ≤ T) (hl : T ≤ lower q 0)
    (he : 16*D*R+wt e ≤ 16*T*(2*lower q 0-T)) :
    Holds D q T x y (√a) :=
  ha.root hD h ht hl ((Holds.exact q D x y).floor hD le_rfl) he

theorem Holds.sqrt_residual (ha : Holds D p R x y a) (hD : 0 < D)
    (hx : x ∈ unit) (hy : y ∈ unit)
    (h : Pack.Check base m n q q p e (4*D))
    {base' m' n' : ℕ} (hi : Pack.Check base' m' n' q v [[D]] w (4*D))
    (hc : 0 < head q) (hu : wt w < fine D) (hm : 4*M*wt v ≤ fine D-wt w)
    (ht : 0 ≤ T) (hl : T ≤ M) (he : 16*D*R+wt e ≤ 16*T*(2*M-T)) :
    Holds D q T x y (√a) :=
  ha.root hD h ht hl
    ((Holds.exact q D x y).slack_floor hD hx hy hc hi (by simp [budget]) hu hm) he

#print axioms Holds.sqrt_span
#print axioms Holds.sqrt_residual
end AppendixE.Fit.Ball
