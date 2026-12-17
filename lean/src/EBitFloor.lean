import EBitAbs

/-! Floor rounding in parallel. Signed entries are biased by a multiple
of the divisor before the unsigned per-lane shift. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 1400000
variable {w n k : ℕ} {x : ℕ → ℤ}

def floorCode (w n k : ℕ) (u : ℤ) : ℤ :=
  (shr (w+1) n k (biasCode w n u):ℤ) - (lanes (w+1) n (2^(w-k)):ℤ)

theorem floor_lane (a : ℤ) (ha : -(2^w:ℤ) ≤ a) (hk : k ≤ w) :
    ((((↑(2^w:ℕ)+a).toNat >>> k):ℕ):ℤ) = ↑(2^(w-k):ℕ)+a/(2^k:ℤ) := by
  have h : (0:ℤ) ≤ ↑(2^w:ℕ)+a := by push_cast;omega
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.toNat_of_nonneg h]
  push_cast
  have he : (2:ℤ)^w = 2^k*2^(w-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
  rw [he,Int.mul_add_ediv_left _ _ (by positivity)]

theorem floorCode_eq (hx : mass n x < (2^w:ℤ)) (hk : k ≤ w) :
    floorCode w n k (spack (w+1) n x) =
      spack (w+1) n (fun i => x i / (2^k:ℤ)) := by
  have h : ∀ i<n, |x i| < (2^w:ℤ) := fun i hi => (mass_entry hi).trans_lt hx
  have hu := biased_lt (w:=w) (x:=x) (n:=n) fun i hi => (abs_lt.mp (h i hi)).2
  rw [floorCode,biased_eq (fun i hi => (abs_lt.mp (h i hi)).1.le),←pack_shr _ hu,
    ←pack_const,sub_eq_iff_eq_add,←spack_nat,←spack_nat,←spack_add]
  exact spack_congr fun i hi => (floor_lane _ (abs_lt.mp (h i hi)).1.le hk).trans (add_comm _ _)

theorem abs_floor (a : ℤ) (k : ℕ) : |a/(2^k:ℤ)| ≤ |a| := by
  have h : (0:ℤ)<2^k := by positivity
  have hu : |a| ≤ |a| * 2^k :=
    le_mul_of_one_le_right (abs_nonneg _) (by omega)
  rw [abs_le]
  exact ⟨Int.le_ediv_of_mul_le h (by rw [neg_mul]; exact (neg_le_neg hu).trans (neg_abs_le _)),
    Int.ediv_le_of_le_mul h ((le_abs_self _).trans hu)⟩

theorem mass_floor (n k : ℕ) (x : ℕ → ℤ) :
    mass n (fun i => x i / (2^k:ℤ)) ≤ mass n x :=
  sum_le_sum fun i _ => abs_floor (x i) k

#print axioms floorCode_eq
#print axioms mass_floor
end AppendixE.Bit
