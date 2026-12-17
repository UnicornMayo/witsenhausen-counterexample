import EBitFlat
import EBitSigned

/-! Signed rectangular recentering with a bias added before the shift
and removed only on the modes retained by the mask. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 1600000

def scrop (w m n b : ℕ) (v : ℤ) : ℤ :=
  ↑(crop w m n ((lanes w ((4*m+1)*(4*n+1)) b : ℤ)+v).toNat) -
    ↑(lanes (w*(4*m+1)) (2*n+1) (lanes w (2*m+1) b))

theorem spack_crop {w m n b : ℕ} {x : ℕ → ℤ}
    (hx : ∀ i < (4*m+1)*(4*n+1), -(b:ℤ) ≤ x i ∧ (b:ℤ)+x i < 2^w) :
    scrop w m n b (spack w ((4*m+1)*(4*n+1)) x) =
      spack w ((4*m+1)*(4*n+1)) (retain m n x) := by
  have hb := pack_biased w (b:=b) (x:=x) (n:=(4*m+1)*(4*n+1)) fun i hi => (hx i hi).1
  have hu : ∀ i<(4*m+1)*(4*n+1), biased b x i < 2^w := by
    intro i hi
    unfold biased
    have hs := (hx i hi).2
    norm_cast at hs
    have : 0 < 2^w := Nat.pow_pos (by decide)
    omega
  rw [pack_const] at hb
  rw [scrop,←hb,Int.toNat_natCast,pack_crop hu,←retain_const,
    sub_eq_iff_eq_add,←spack_nat,←spack_nat,←spack_add]
  apply spack_congr
  intro i _
  unfold retain
  split_ifs with hi
  · have he := (hx _ (retain_index hi)).1
    unfold biased
    dsimp only
    omega
  simp

theorem spack_crop_abs {w m n : ℕ} {x : ℕ → ℤ}
    (hx : ∀ i < (4*m+1)*(4*n+1), |x i| < (2^w:ℤ)) :
    scrop (w+1) m n (2^w) (spack (w+1) ((4*m+1)*(4*n+1)) x) =
      spack (w+1) ((4*m+1)*(4*n+1)) (retain m n x) := by
  apply spack_crop
  intro i hi
  have hh := abs_lt.mp (hx i hi)
  push_cast
  rw [pow_succ]
  omega

#print axioms spack_crop
#print axioms spack_crop_abs
end AppendixE.Bit
