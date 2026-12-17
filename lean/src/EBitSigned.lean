import EBit
import EPack

/-! Signed lanes. A central bias permits the use of unsigned parallel
operations while retaining exact control of negative coefficients. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 1800000

def spack (w n : ℕ) (x : ℕ → ℤ) : ℤ := ∑ i ∈ range n, x i * (2^w:ℤ)^i
def mass (n : ℕ) (x : ℕ → ℤ) : ℤ := ∑ i ∈ range n, |x i|
def biased (b : ℕ) (x : ℕ → ℤ) (i : ℕ) := ((b:ℤ)+x i).toNat

variable {w n b : ℕ} {x y : ℕ → ℤ}

theorem spack_congr (h : ∀ i<n, x i = y i) : spack w n x = spack w n y :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem spack_neg (w n : ℕ) (x : ℕ → ℤ) :
    spack w n (fun i => -(x i)) = -spack w n x := by
  simp [spack,neg_mul]

theorem spack_add (w n : ℕ) (x y : ℕ → ℤ) :
    spack w n (fun i => x i+y i) = spack w n x + spack w n y := by
  simp [spack,add_mul,Finset.sum_add_distrib]

theorem spack_nat (w n : ℕ) (x : ℕ → ℕ) :
    spack w n (fun i => (x i:ℤ)) = (pack w n x:ℤ) := by
  unfold spack pack
  push_cast
  rfl

theorem pack_biased (w : ℕ) (h : ∀ i<n, -(b:ℤ) ≤ x i) :
    (pack w n (biased b x):ℤ) = (pack w n (fun _ => b):ℤ) + spack w n x := by
  rw [← spack_nat,← spack_nat,← spack_add]
  apply spack_congr
  intro i hi
  exact Int.toNat_of_nonneg (by linarith only [h i hi])

theorem biased_lt (h : ∀ i<n, x i < (2^w:ℤ)) :
    ∀ i<n, biased (2^w) x i < 2^(w+1) := by
  intro i hi
  have hp : (0:ℕ)<2^w := by positivity
  rw [biased, pow_succ]
  have hh := h i hi
  norm_cast at hh
  omega

theorem mass_entry (hi : b<n) : |x b| ≤ mass n x :=
  single_le_sum (f:=fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)

theorem mass_nonneg (n : ℕ) (x : ℕ → ℤ) : 0 ≤ mass n x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

#print axioms pack_biased
end AppendixE.Bit
