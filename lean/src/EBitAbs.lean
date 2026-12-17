import EBitSigned
import EBitFast

/-! Extract the positive parts of signed, centered digits using one
parallel shift and one bit mask. The sum of the absolute coefficients
is then recovered modulo the radix minus one. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 2100000

def biasCode (w n : ℕ) (u : ℤ) := ((lanes (w+1) n (2^w):ℤ)+u).toNat
def takePositive (w n u : ℕ) := u &&& ((2^w-1)*shr (w+1) n w u)
def normCode (w n : ℕ) (u : ℤ) : ℕ :=
  (takePositive w n (biasCode w n u) + takePositive w n (biasCode w n (-u))) % (2^(w+1)-1)

variable {w n : ℕ} {x : ℕ → ℤ}

theorem biased_eq (h : ∀ i<n, -(2^w:ℤ) ≤ x i) :
    biasCode w n (spack (w+1) n x) = pack (w+1) n (biased (2^w) x) := by
  have hl : ∀ i<n, -((2^w:ℕ):ℤ) ≤ x i := by push_cast;exact h
  rw [biasCode,←pack_const,←pack_biased _ hl,Int.toNat_natCast]

theorem lane_positive (w : ℕ) (a : ℤ) (h : |a| < (2^w:ℤ)) :
    let v := (((2^w:ℕ):ℤ)+a).toNat
    ((2^w-1)*(v >>> w)) < 2^(w+1) ∧ (v &&& ((2^w-1)*(v >>> w)))=a.toNat := by
  have hp : (0:ℕ)<2^w := by positivity
  have ha := abs_lt.mp h
  norm_cast at ha
  let v := (((2^w:ℕ):ℤ)+a).toNat
  change ((2^w-1)*(v >>> w)) < 2^(w+1) ∧ (v &&& ((2^w-1)*(v >>> w)))=a.toNat
  rw [Nat.shiftRight_eq_div_pow,pow_succ]
  by_cases h₀ : a<0
  · have hv : v < 2^w := by unfold v;omega
    rw [Nat.div_eq_of_lt hv,mul_zero,Nat.and_zero]
    omega
  have hv : v=2^w+a.toNat := by unfold v; omega
  have hu : a.toNat < 2^w := by omega
  have hd : v/2^w=1 := by
    rw [hv,add_comm,Nat.add_div_right _ hp,Nat.div_eq_of_lt hu]
  rw [hd,mul_one,Nat.and_two_pow_sub_one_eq_mod,hv,Nat.add_mod_left,Nat.mod_eq_of_lt hu]
  omega

theorem extract (h : ∀ i<n, |x i| < (2^w:ℤ)) :
    takePositive w n (biasCode w n (spack (w+1) n x)) =
      pack (w+1) n (fun i => (x i).toNat) := by
  have hu := biased_lt (w:=w) (x:=x) (n:=n) fun i hi => (abs_lt.mp (h i hi)).2
  rw [takePositive,biased_eq (fun i hi => (abs_lt.mp (h i hi)).1.le),
    ←pack_shr _ hu,←pack_mul,←pack_and (y:=fun i => (2^w-1)*(biased (2^w) x i >>> w)) hu (fun i hi => (lane_positive w _ (h i hi)).1)]
  exact pack_congr fun i hi => (lane_positive w _ (h i hi)).2

theorem mod_pack (w n : ℕ) (x : ℕ → ℕ) :
    pack w n x ≡ ∑ i ∈ range n, x i [MOD 2^w-1] := by
  have hv : 2^w ≡ 1 [MOD 2^w-1] := by
    have hp : (0:ℕ)<2^w := by positivity
    show 2^w % (2^w-1) = 1 % (2^w-1)
    rw [Nat.mod_eq_sub_mod (show 2^w≥2^w-1 by omega),show 2^w-(2^w-1)=1 by omega]
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pack_snoc,sum_range_succ]
    exact ih.add (by simpa only [one_pow,mul_one] using (hv.pow n).mul_left (x n))

theorem norm_eq (h : mass n x < (2^w:ℤ)) :
    (normCode w n (spack (w+1) n x):ℤ) = mass n x := by
  have hu : ∀ i<n, |x i| < (2^w:ℤ) := fun i hi => (mass_entry hi).trans_lt h
  have hv : ∀ i<n, |-(x i)| < (2^w:ℤ) := fun i hi => by rw [abs_neg];exact hu i hi
  rw [normCode,extract hu,←spack_neg,extract hv]
  have hr := (mod_pack (w+1) n (fun i => (x i).toNat)).add
    (mod_pack (w+1) n (fun i => (-x i).toNat))
  unfold Nat.ModEq at hr
  rw [hr]
  have he : (↑((∑ i ∈ range n, (x i).toNat)+(∑ i ∈ range n, (-x i).toNat)):ℤ)=mass n x := by
    rw [←Finset.sum_add_distrib,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add]
    rcases abs_cases (x i) with ⟨hp,_⟩|⟨hp,_⟩ <;> omega
  rw [Nat.mod_eq_of_lt,he]
  have hp : (0:ℕ)<2^w := by positivity
  norm_cast at h
  rw [pow_succ]
  omega

#print axioms norm_eq
end AppendixE.Bit
