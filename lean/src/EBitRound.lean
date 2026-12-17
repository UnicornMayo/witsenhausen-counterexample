import EBitCandidate

/-! Exact nonnegative residues of signed floor rounding. In particular
the error mass is obtained by one reduction modulo the radix minus one. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 1700000
variable {w n k : ℕ} {x : ℕ → ℤ}

def floorRem (k : ℕ) (x : ℕ → ℤ) (i : ℕ) := x i % (2^k:ℤ)

def floorError (w n k : ℕ) (u : ℤ) : ℤ :=
  ((u-(2^k:ℤ)*floorCode w n k u).toNat % (2^(w+1)-1):ℕ)

theorem floorRem_nonneg (k : ℕ) (x : ℕ → ℤ) (i : ℕ) :
    0 ≤ floorRem k x i := Int.emod_nonneg _ (by positivity)

theorem floorRem_eq (k : ℕ) (x : ℕ → ℤ) (i : ℕ) :
    x i - (2^k:ℤ)*(x i/(2^k:ℤ)) = floorRem k x i := by
  rw [sub_eq_iff_eq_add]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem floorRem_mass (n k : ℕ) (x : ℕ → ℤ) :
    mass n (floorRem k x) ≤ (n:ℤ)*(2^k-1) := by
  have hs : (∑ _i ∈ range n, ((2:ℤ)^k-1)) = n*(2^k-1:ℤ) := by simp;ring
  apply le_trans _ hs.le
  refine sum_le_sum fun i _ => ?_
  rw [abs_of_nonneg (floorRem_nonneg _ _ _)]
  exact Int.le_sub_one_of_lt (Int.emod_lt_of_pos _ (by positivity))

theorem floorRem_spack (hx : mass n x < (2^w:ℤ)) (hk : k≤w) :
    spack (w+1) n x - (2^k:ℤ)*floorCode w n k (spack (w+1) n x) =
      spack (w+1) n (floorRem k x) := by
  rw [floorCode_eq hx hk,spack,spack,spack,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_assoc,←sub_mul,floorRem_eq]

theorem floorError_eq (hx : mass n x < (2^w:ℤ)) (hk : k≤w)
    (he : mass n (floorRem k x) < (2^(w+1)-1:ℤ)) :
    floorError w n k (spack (w+1) n x) = mass n (floorRem k x) := by
  let y i := (floorRem k x i).toNat
  have hp : spack (w+1) n (floorRem k x) = ↑(pack (w+1) n y) := by
    rw [←spack_nat]
    exact spack_congr fun i _ => (Int.toNat_of_nonneg (floorRem_nonneg k x i)).symm
  have hm : ↑(∑ i ∈ range n, y i) = mass n (floorRem k x) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => by
      rw [abs_of_nonneg (floorRem_nonneg k x i)]
      exact Int.toNat_of_nonneg (floorRem_nonneg k x i)
  have ht := mod_pack (w+1) n y
  unfold Nat.ModEq at ht
  rw [floorError,floorRem_spack hx hk,hp,Int.toNat_natCast,ht,Nat.mod_eq_of_lt,hm]
  have hh : (0:ℕ)<2^(w+1) := by positivity
  apply (Nat.cast_lt (α:=ℤ)).mp
  rw [Nat.cast_sub hh,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hm]
  exact he

theorem floorError_bound (hx : mass n x < (2^w:ℤ)) (hk : k≤w)
    (he : (n:ℤ)*(2^k-1) < 2^(w+1)-1) :
    floorError w n k (spack (w+1) n x) ≤ (n:ℤ)*(2^k-1) := by
  rw [floorError_eq hx hk ((floorRem_mass _ _ _).trans_lt he)]
  exact floorRem_mass _ _ _

theorem mass_scaled_floor (n k : ℕ) (x : ℕ → ℤ) :
    (2^k:ℤ)*mass n (fun i => x i/(2^k:ℤ)) ≤ mass n x + mass n (floorRem k x) := by
  rw [mass,mass,mass,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h : (2^k:ℤ)*(x i/(2^k:ℤ)) = x i-floorRem k x i := by
    rw [←floorRem_eq];ring
  calc
    _ = |(2^k:ℤ)*(x i/(2^k:ℤ))| := by rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^k)]
    _ ≤ _ := by rw [h];exact abs_sub _ _

#print axioms floorError_eq
#print axioms floorError_bound
#print axioms mass_scaled_floor
end AppendixE.Bit
