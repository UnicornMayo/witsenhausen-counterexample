import EReferenceBox

noncomputable section
namespace AppendixE.Sign
open Set
set_option maxHeartbeats 1800000

def envelope (d m : ℤ) : ℕ → Z
  | 0 => [m]
  | n+1 => lin d d (envelope d m n)

theorem envelope_eq (u : ℝ) (d m : ℤ) (n : ℕ) :
    Sign.read u (envelope d m n) = (d+d*u)^n*m := by
  induction n with
  | zero => simp [envelope,Sign.read]
  | succ n ih => rw [envelope,read_lin,ih];ring

def control (k : ℕ) : Z → Grid → Bool
  | [], p => p.all List.isEmpty
  | m::t, p => decide (((k*Exact.norm (col p):ℕ):ℤ) ≤ m) && control k t (drop p)

theorem control_bound {u : ℝ} (hu : 0 ≤ u) (y : ℝ) (p : Grid) (ms : Z) (k : ℕ)
    (hm : control k ms p = true) : k*|mix u y 0 p| ≤ Sign.read u ms := by
  induction ms generalizing p with
  | nil => rw [end_zero p y u 0 hm,Sign.read,abs_zero,mul_zero]
  | cons m t ih =>
    rw [control,Bool.and_eq_true,decide_eq_true_eq] at hm
    rw [split,Sign.read]
    have hh : (k:ℝ)*(Exact.norm (col p):ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg k)).trans
    rw [abs_mul,abs_of_nonneg hu,mul_add,mul_left_comm (k:ℝ) u]
    exact add_le_add ((mul_le_mul_of_nonneg_left (Exact.series_bound _ _ _) (Nat.cast_nonneg k)).trans hh)
      (mul_le_mul_of_nonneg_left (ih _ hm.2) hu)

theorem hom_bound {n k : ℕ} {m d : ℤ} {x : ℝ} {p : Grid}
    (hd : 0 < d) (hx : x ∈ Icc (-1) 1) (y : ℝ)
    (hn : p.all (fun r => decide (r.length = n)) = true)
    (hc : control k (envelope d m n) (lift (-d) (d+1) d p) = true) :
    k*|surface x y 0 p| ≤ (m:ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ha : ((-d:ℤ):ℝ) ≤ d*x := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hx.1 hd'.le]
  have hb : (d:ℝ)*x < ((d+1:ℤ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hx.2 hd'.le]
  let u := (d*x-((-d:ℤ):ℝ))/(((d+1:ℤ):ℝ)-d*x)
  have hv : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hb).le
  have hw : 0 < (d:ℝ)+d*u := add_pos_of_pos_of_nonneg hd' (mul_nonneg hd'.le hv)
  have he : ((-d:ℤ):ℝ)+((d+1:ℤ):ℝ)*u=x*(d+d*u) := by
    have hh : u*(((d+1:ℤ):ℝ)-d*x)=d*x-((-d:ℤ):ℝ) := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    linarith only [hh]
  have ht := control_bound hv y _ _ _ hc
  simp only [List.all_eq_true,decide_eq_true_eq] at hn
  rw [lift_eq hx he rfl p 0 n hn,abs_mul,abs_of_pos (pow_pos hw n),envelope_eq] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hw n)
  linarith only [ht]

#print axioms hom_bound
end AppendixE.Sign
