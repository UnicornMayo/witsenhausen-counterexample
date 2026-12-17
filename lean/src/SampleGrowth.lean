import FastSamples
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Repeated squaring after a signed first-order lower bound.
All divisions in SampleNat use nonnegative integers. -/
namespace SampleNat

lemma scale_pos : 0 < (scale:ℚ) := by norm_num [scale]
lemma splits_pos : 0 < (splits:ℚ) := by norm_num [splits]
lemma scale_eq : (scale:ℤ) = BinaryBox.M := by decide
lemma R_eq : BinaryBox.R = (scale:ℚ) := by
  rw [BinaryBox.R, ← scale_eq]
  exact Int.cast_natCast _

private lemma step_grow {i n v : ℕ} (h : (v:ℤ) = BinaryBox.grow i n) :
    (step v:ℤ) = BinaryBox.grow i (n+1) := by
  rw [BinaryBox.grow, ← h, ← scale_eq]
  unfold step
  rw [Int.natCast_ediv, Int.natCast_mul]

private lemma four_grow {i n v : ℕ} (h : (v:ℤ) = BinaryBox.grow i n) :
    (four v:ℤ) = BinaryBox.grow i (n+4) :=
  step_grow (step_grow (step_grow (step_grow h)))

private lemma sixteen_grow {i n v : ℕ} (h : (v:ℤ) = BinaryBox.grow i n) :
    (sixteen v:ℤ) = BinaryBox.grow i (n+16) :=
  four_grow (four_grow (four_grow (four_grow h)))

lemma eighty_grow (i : ℕ) : (eighty i:ℤ) = BinaryBox.grow i 80 :=
  sixteen_grow (sixteen_grow (sixteen_grow (sixteen_grow (sixteen_grow
    (show (i:ℤ) = BinaryBox.grow i 0 by rfl)))))

attribute [local irreducible] step four sixteen eighty BinaryBox.grow

lemma seed_floor (p m d : ℕ) :
    max 0 ⌊((p:ℚ)-m)*scale/d⌋ = (((p-m)*scale/d:ℕ):ℤ) := by
  by_cases h : m ≤ p
  · have he : ((p:ℚ)-m)*scale = (((p-m)*scale:ℕ):ℚ) := by
      rw [Nat.cast_mul, Nat.cast_sub h]
    rw [he, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv,
      max_eq_right (Int.natCast_nonneg _)]
  · have hm : (p:ℚ) ≤ m := by exact_mod_cast (le_of_not_ge h)
    have he : ((p:ℚ)-m)*scale/d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) scale_pos.le) (by positivity)
    have hh := Int.floor_le_floor he
    rw [Int.floor_zero] at hh
    rw [max_eq_left hh, Nat.sub_eq_zero_of_le (by omega), zero_mul, Nat.zero_div, Int.natCast_zero]

private lemma from_grow (v : ℕ) (i : ℤ) (hi : i = (v:ℤ)) :
    ((BinaryBox.grow i 80:ℤ):ℚ)/BinaryBox.R = (eighty v:ℚ)/scale := by
  have he : BinaryBox.grow i 80 = (eighty v:ℤ) :=
    (congrArg (fun z => BinaryBox.grow z 80) hi).trans (eighty_grow v).symm
  exact congrArg₂ (fun x y : ℚ => x/y)
    ((congrArg (fun z : ℤ => (z:ℚ)) he).trans (Int.cast_natCast _)) R_eq

lemma lower_aux (x : ℚ) (v : ℕ) (h : max 0 ((x/2^80 + 1) * BinaryBox.R).floor = (v:ℤ)) :
    BinaryBox.lower x = (eighty v:ℚ)/scale := by
  exact from_grow v _ h

private lemma floor_match (x : ℚ) : x.floor = ⌊x⌋ := rfl

private lemma seed_algebra (p m b s t : ℚ) (hb : 0 < b) (hs : 0 < s) :
    ((p-m)/b/s + 1) * t = ((b*s+p)-m)*t/(b*s) := by
  field_simp
  ring

lemma seed_eq (p m b : ℕ) (hb : 0 < b) :
    max 0 ((((p:ℚ)-m)/b/2^80 + 1) * BinaryBox.R).floor =
      (((b*splits+p-m)*scale/(b*splits):ℕ):ℤ) := by
  have hsplit : (2:ℚ)^80 = (splits:ℚ) := by rw [splits, Nat.cast_pow, Nat.cast_ofNat]
  have hh := seed_algebra p m b splits scale (by exact_mod_cast hb) splits_pos
  have hf := seed_floor (b*splits+p) m (b*splits)
  rw [Nat.cast_add, Nat.cast_mul] at hf
  rw [floor_match, hsplit, R_eq, hh]
  exact hf

lemma lower_eq (p m b : ℕ) (hb : 0 < b) :
    BinaryBox.lower (((p:ℚ)-m)/b) = (lower p m b : ℚ)/scale :=
  lower_aux (((p:ℚ)-m)/b) ((b*splits+p-m)*scale/(b*splits)) (seed_eq p m b hb)

end SampleNat
