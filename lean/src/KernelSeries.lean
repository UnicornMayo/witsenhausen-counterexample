import KernelSegments
import Primitive
import SourceIntegral

/-!
An exact scaled Taylor enclosure for the two unnormalized Gaussian
functions. The arguments j/2000 are measured in standard deviations.
The sums for even and odd powers use the same nonnegative variable j^4.
-/
namespace SourceKernel
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

lemma fact_eq (n : ℕ) : fact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n h => rw [fact,Nat.factorial_succ,h]

lemma D_pos : 0 < D := by decide +kernel

/-- This is the entire finite check for exactness of the Taylor coefficients.
One test for each of the 101 denominators in each family suffices. -/
private theorem denominator_test (g : Bool) :
    every (fun i => decide (coeff g i * den g i = D)) 0 101 = true := by
  cases g <;> decide +kernel

lemma denominator (g : Bool) (i : ℕ) (hi : i < 101) :
    coeff g i * den g i = D :=
  of_decide_eq_true (run (denominator_test g) i (Nat.zero_le _) hi)

lemma eval_eq (g : Bool) (j a n : ℕ) :
    j^(deg g a) * eval g (j^4) a n =
      ∑ i ∈ range n, term g j (a+2*i) := by
  induction n generalizing a with
  | zero => simp [eval]
  | succ n ih =>
    have hdeg : deg g (a+2) = deg g a + 4 := by unfold deg; omega
    rw [eval, sum_range_succ',mul_add,← mul_assoc,← pow_add,← hdeg,ih]
    simp only [mul_zero,add_zero]
    rw [add_comm]
    apply congrArg (· + term g j a)
    exact sum_congr rfl fun i _ => congrArg (term g j) (by omega)

lemma parity (i : ℕ) : (-1:ℝ)^(2*i) = 1 := by
  rw [pow_mul]; norm_num

lemma even_odd (f : ℕ → ℕ) (n : ℕ) :
    ((∑ i ∈ range n, f (0+2*i) : ℕ):ℝ) -
      ((∑ i ∈ range n, f (1+2*i) : ℕ):ℝ) =
    ∑ i ∈ range (2*n), (-1:ℝ)^i * (f i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ (f:=fun i => (-1:ℝ)^i*(f i:ℝ)),
      sum_range_succ (f:=fun i => (-1:ℝ)^i*(f i:ℝ)),← ih]
    rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_add,
      pow_succ (-1:ℝ) (2*n),parity,zero_add,add_comm 1 (2*n)]
    ring

noncomputable def signedSum (g : Bool) (j n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1:ℝ)^i * (term g j i:ℝ)

lemma endpoints (g : Bool) (j : ℕ) :
    ((poly g j).lo:ℝ) = signedSum g j 100 ∧
    ((poly g j).hi:ℝ) = signedSum g j 101 := by
  have lo : ((short g j):ℝ) = signedSum g j 100 := by
    rw [short_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,side,side,eval_eq,eval_eq]
    exact even_odd (term g j) 50
  refine ⟨lo,?_⟩
  change ((short g j + term g j 100 : ℤ):ℝ) = _
  rw [Int.cast_add,Int.cast_natCast,lo,signedSum,signedSum,
    sum_range_succ (n:=100),show (-1:ℝ)^100=1 by norm_num,one_mul]

lemma term_G (j i : ℕ) (hi : i < 101) :
    (term true j i:ℝ) = (D:ℝ) *
      (((j:ℝ)/2000)^(2*i+1) / (2^i * (Nat.factorial i:ℝ) * (2*(i:ℝ)+1))) := by
  have hc : (coeff true i:ℝ) * (den true i:ℝ) = (D:ℝ) := by
    exact_mod_cast denominator true i hi
  rw [← hc,term,den,fact_eq]
  simp only [deg,ite_true]
  push_cast
  rw [div_pow]
  have hf := Nat.factorial_pos i
  field_simp

lemma term_F (j i : ℕ) (hi : i < 101) :
    (term false j i:ℝ) = (D:ℝ) *
      ((((j:ℝ)/2000)^2/2)^i / (Nat.factorial i:ℝ)) := by
  have hc : (coeff false i:ℝ) * (den false i:ℝ) = (D:ℝ) := by
    exact_mod_cast denominator false i hi
  rw [← hc,term,den,fact_eq]
  simp only [deg,Bool.false_eq_true,ite_false,add_zero,mul_one]
  push_cast
  rw [div_pow,← pow_mul,div_pow]
  have hf := Nat.factorial_pos i
  field_simp

lemma sum_G (j n : ℕ) (hn : n ≤ 101) :
    signedSum true j n = (D:ℝ) * AppendixC.primitive n ((j:ℝ)/2000) := by
  rw [signedSum,AppendixC.primitive,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [term_G _ _ ((mem_range.mp hi).trans_le hn)]
  ring

lemma sum_F (j n : ℕ) (hn : n ≤ 101) :
    signedSum false j n = (D:ℝ) * AppendixC.alt n (((j:ℝ)/2000)^2/2) := by
  rw [signedSum,AppendixC.alt,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [term_F _ _ ((mem_range.mp hi).trans_le hn)]
  ring

def Contains (b : Box) (x : ℝ) : Prop :=
  (b.lo:ℝ) ≤ (D:ℝ)*x ∧ (D:ℝ)*x ≤ (b.hi:ℝ)

set_option maxHeartbeats 100000
lemma bounds_of_endpoints {g : Bool} {j : ℕ} {x u v : ℝ}
    (hl : signedSum g j 100 = (D:ℝ)*u) (hu : signedSum g j 101 = (D:ℝ)*v)
    (h1 : u ≤ x) (h2 : x ≤ v) :
    Contains (poly g j) x := by
  have hD := Nat.cast_nonneg (α := ℝ) D
  obtain ⟨hlo,hhi⟩ := endpoints g j
  exact ⟨(hlo.trans hl).trans_le (mul_le_mul_of_nonneg_left h1 hD),
    (mul_le_mul_of_nonneg_left h2 hD).trans_eq (hhi.trans hu).symm⟩

theorem encloses_G (j : ℕ) :
    Contains (poly true j) (∫ t in (0:ℝ)..(j:ℝ)/2000, exp (-(t^2)/2)) :=
  bounds_of_endpoints (sum_G j 100 (by decide)) (sum_G j 101 le_rfl)
    (AppendixC.gaussian_lower ((j:ℝ)/2000) (by positivity) 100 (by decide))
    (AppendixC.gaussian_upper ((j:ℝ)/2000) (by positivity) 101 (by decide))

theorem encloses_F (j : ℕ) :
    Contains (poly false j) (exp (-(((j:ℝ)/2000)^2/2))) :=
  bounds_of_endpoints (sum_F j 100 (by decide)) (sum_F j 101 le_rfl)
    ((AppendixC.alt_bounds 100 (((j:ℝ)/2000)^2/2) (by positivity)).1 (by decide))
    ((AppendixC.alt_bounds 101 (((j:ℝ)/2000)^2/2) (by positivity)).2 (by decide))

end SourceKernel
