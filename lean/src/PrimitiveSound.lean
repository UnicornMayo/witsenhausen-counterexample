import Primitive
import SampleSound
import SourceBox
namespace SourceBox
open Real BinaryBox
set_option maxHeartbeats 800000
def Contains (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
theorem fact (i : Nat) : factorial i = Nat.factorial i := by
  induction i with
  | zero => rfl
  | succ i h => simp only [factorial,h,Nat.factorial_succ]

theorem divide_bound (a b : Int) (hb : 0 < b) :
    ((a/b:Int):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:Int):ℝ)+1 := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',
    by exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le⟩

theorem term_bound (j i : ℕ) :
    let a := ((M:ℝ) * ((-1:ℝ)^i * ((j:ℝ)/2000)^(2*i+1) /
      (2^i*(Nat.factorial i:ℝ)*(2*(i:ℝ)+1))))
    (term j i:ℝ) ≤ a ∧ a ≤ (term j i:ℝ)+1 := by
  let p := (-1:Int)^i*M*((j:Int)^(2*i+1))
  let q := (2000:Int)^(2*i+1)*2^i*(factorial i:Int)*(2*(i:Int)+1)
  have hq : 0 < q := by
    dsimp [q]
    rw [fact]
    have := Nat.factorial_pos i
    positivity
  have e : (p:ℝ)/q = ((M:ℝ) * ((-1:ℝ)^i * ((j:ℝ)/2000)^(2*i+1) /
      (2^i*(Nat.factorial i:ℝ)*(2*(i:ℝ)+1)))) := by
    dsimp [p,q]
    rw [fact]
    push_cast
    have := Nat.factorial_pos i
    rw [div_pow]
    field_simp
  dsimp only
  rw [← e]
  exact divide_bound _ _ hq

theorem accum_bound (j n : ℕ) :
    (accum j n:ℝ) ≤ M * AppendixC.primitive n ((j:ℝ)/2000) ∧
    (M:ℝ) * AppendixC.primitive n ((j:ℝ)/2000) ≤ (accum j n:ℝ)+n := by
  induction n with
  | zero => simp [accum, AppendixC.primitive]
  | succ n h =>
    obtain ⟨ht,hu⟩ := term_bound j n
    simp only [AppendixC.primitive, Finset.sum_range_succ, accum, Int.cast_add,
      Nat.cast_succ] at h ⊢
    constructor <;> linarith

theorem bound_one (j : ℕ) :
    Contains (one j) (∫ t in (0:ℝ)..(j:ℝ)/2000, exp (-(t^2)/2)) := by
  have hp : (0:ℝ) < M := by exact_mod_cast Mpos
  have hl := AppendixC.gaussian_lower ((j:ℝ)/2000) (by positivity) 100 (by decide)
  have hh := AppendixC.gaussian_upper ((j:ℝ)/2000) (by positivity) 101 (by decide)
  have H := (accum_bound j 101).2
  rw [show accum j 101 = accum j 100 + term j 100 by rfl] at H
  simp only [Contains, one, R, Rat.cast_div, Rat.cast_intCast, div_le_iff₀ hp,
    le_div_iff₀ hp]
  constructor
  · rw [mul_comm]; exact (accum_bound j 100).1.trans (mul_le_mul_of_nonneg_left hl hp.le)
  · rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left hh hp.le).trans
    push_cast at H ⊢
    exact H

theorem bound_value (j : ℕ) : Contains (value j) (exp (-(((j:ℝ)/2000)^2/2))) := by
  let a : ℚ := ((j:ℚ)/2000)^2/2
  have ha : -(a:ℝ) = -(((j:ℝ)/2000)^2/2) := by dsimp [a]; push_cast; rfl
  rw [← ha]
  refine ⟨?_,?_⟩
  · simpa only [Rat.cast_neg, value, a] using lower_le (-a)
  · change exp (-(a:ℝ)) ≤ ((if 0 < lower a then 1/lower a else 1 : ℚ):ℝ)
    split
    next h =>
      have ht := upper_le (-a) (by rwa [neg_neg])
      simpa only [neg_neg,Rat.cast_neg] using ht
    next =>
      rw [Rat.cast_one, Real.exp_le_one_iff, neg_nonpos]
      dsimp [a]; positivity

theorem fetch_cache (f : Nat → Box) (j : Nat) : fetch (cache f) f j = f j := by
  unfold fetch cache
  split
  · rw [Array.getElem_ofFn]
  · rfl

variable {a b : Box} {x y : ℝ}
theorem box_zero : Contains zero 0 := by simp [Contains, zero]
theorem box_add (h : Contains a x) (k : Contains b y) : Contains (add a b) (x+y) := by
  simp only [Contains,add,Rat.cast_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩
theorem box_sub (h : Contains a x) (k : Contains b y) : Contains (sub a b) (x-y) := by
  simp only [Contains,sub,Rat.cast_sub]
  exact ⟨sub_le_sub h.1 k.2, sub_le_sub h.2 k.1⟩
theorem box_mul (i : Int) (h : Contains a x) : Contains (times i a) ((i:ℝ)*x) := by
  unfold times
  split
  next hi =>
    have hi' : (0:ℝ) ≤ i := by exact_mod_cast hi
    simp only [Contains, Rat.cast_mul, Rat.cast_intCast]
    exact ⟨mul_le_mul_of_nonneg_left h.1 hi', mul_le_mul_of_nonneg_left h.2 hi'⟩
  next hi =>
    have hi' : (i:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hi).le
    simp only [Contains, Rat.cast_mul, Rat.cast_intCast]
    exact ⟨mul_le_mul_of_nonpos_left h.2 hi', mul_le_mul_of_nonpos_left h.1 hi'⟩

theorem integer {v : ℤ} (h : Contains a x) (k : agrees a v = true) :
    0 ≤ v ∧ ⌊2000000000*x/√(2*π)⌋ = v := by
  simp only [agrees,decide_eq_true_eq] at k
  obtain ⟨hv,hl,hh⟩ := k
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv
  have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
  have hh' := (Rat.cast_lt (K:=ℝ)).mpr hh
  push_cast at hl' hh'
  have hr : 0 < √(2*π) := by positivity
  rw [Int.floor_eq_iff,le_div_iff₀ hr,div_lt_iff₀ hr]
  exact ⟨hv,(mul_le_mul_of_nonneg_left pi_bounds.2 hv').trans
    (hl'.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num))),
    (mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans_lt
      (hh'.trans_le (mul_le_mul_of_nonneg_left pi_bounds.1 (by positivity)))⟩

end SourceBox
