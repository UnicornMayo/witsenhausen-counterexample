import KernelSeries
import SampleSound

/-! The common denominator permits integer additions and subtractions
through both halves of every hat, including the truncated end hats.
Only the final comparison uses the bounds on √(2π). -/
namespace SourceKernel
open Real SourceBox
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem box_zero : Contains zero 0 := by simp [Contains,zero]

theorem box_add {a b : Box} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (add a b) (x+y) := by
  simp only [Contains,add,Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem box_sub {a b : Box} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (sub a b) (x-y) := by
  simp only [Contains,sub,Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

theorem box_mul (i : ℤ) {a : Box} {x : ℝ} (ha : Contains a x) :
    Contains (times i a) ((i:ℝ)*x) := by
  rw [Contains,mul_left_comm (D:ℝ) (i:ℝ),times]
  split
  next h =>
    have hh : (0:ℝ) ≤ i := by exact_mod_cast h
    simp only [Int.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left ha.1 hh,mul_le_mul_of_nonneg_left ha.2 hh⟩
  next h =>
    have hh : (i:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    simp only [Int.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left ha.2 hh,mul_le_mul_of_nonpos_left ha.1 hh⟩

theorem primitive_bound (i : ℤ) : Contains (primitive i) (G i) := by
  unfold primitive G
  split
  · simpa only [zero_sub] using box_sub box_zero (encloses_G i.natAbs)
  · exact encloses_G _

theorem density_bound (i : ℤ) : Contains (density i) (F i) := encloses_F _

theorem half_bound (i b : ℤ) : Contains (half i b) (realHalf i b) := by
  unfold half realHalf
  refine box_add (box_mul _ (box_sub (primitive_bound _) (primitive_bound _))) ?_
  simpa only [Int.cast_ofNat] using
    box_mul 400 (box_sub (density_bound (5*i+5*b)) (density_bound (5*i)))

theorem hat_bound (i : ℕ) : Contains (hat i) (realHat i) := by
  unfold hat realHat
  apply box_add (half_bound _ _)
  split
  · exact half_bound _ _
  · exact box_zero

theorem weight_bound (i n : ℕ) : Contains (weight i n) (realWeight i n) :=
  box_sub (primitive_bound _) (primitive_bound _)

theorem floor_eq {v : ℕ} {b : Box} {x : ℝ}
    (hb : Contains b x) (hv : agrees b v = true) :
    ⌊2000000000*x/√(2*π)⌋ = (v:ℤ) := by
  have hd : (0:ℝ) < D := by exact_mod_cast D_pos
  have hp : (0:ℝ) < √(2*π) := by positivity
  simp only [agrees,decide_eq_true_eq] at hv
  obtain ⟨hl,hu⟩ := hb
  have h1 : (v:ℝ)*2506628274631000503*(D:ℝ) ≤
      2000000000000000000000000000*(b.lo:ℝ) := by exact_mod_cast hv.1
  have h2 : 2000000000000000000000000000*(b.hi:ℝ) <
      ((v:ℝ)+1)*2506628274631000502*(D:ℝ) := by exact_mod_cast hv.2
  rw [Int.floor_eq_iff,Int.cast_natCast,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · apply (mul_le_mul_of_nonneg_left BinaryBox.pi_bounds.2
      (show (0:ℝ) ≤ v by positivity)).trans
    apply le_of_mul_le_mul_right _ hd
    norm_num [BinaryBox.qHi]
    linarith only [h1,hl]
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left BinaryBox.pi_bounds.1
      (show (0:ℝ) ≤ (v:ℝ)+1 by positivity))
    apply lt_of_mul_lt_mul_right _ hd.le
    norm_num [BinaryBox.qLo]
    linarith only [h2,hu]

def Accurate (data : Grid.Rows) : Prop :=
    (∀ i : ℕ, i ≤ 1600 → 0 ≤ Grid.readAt data 0 i ∧
       ⌊2000000000*realHat i/√(2*π)⌋ = Grid.readAt data 0 i) ∧
    (∀ n : ℕ, n < 38 → ∀ i : ℕ, i ≤ 480 → 0 ≤ Grid.readAt data (n+1) i ∧
       ⌊2000000000*Tilt.mass ((i:ℝ)/100)
         (Tilt.vertexRadius (decide (n<25)) (Grid.mark n))/√(2*π)⌋ = Grid.readAt data (n+1) i)

theorem verified_sound {get : ℕ → ℕ → ℕ} {data : Grid.Rows}
    (hr : ∀ i j, Grid.readAt data i j = (get i j:ℤ))
    (hv : Verified get) : Accurate data := by
  constructor
  · intro i hi
    rw [hr]
    exact ⟨by positivity, floor_eq (hat_bound i)
      (hv 0 (by decide) (by decide) i (Nat.zero_le _) (by simp;omega))⟩
  · intro n hn i hi
    rw [hr,← realWeight_eq]
    have hh := hv (n+1) (Nat.zero_le _) (by omega) i (Nat.zero_le _) (by simp; omega)
    simp only [price, Nat.succ_ne_zero, ite_false,Nat.add_sub_cancel] at hh
    exact ⟨by positivity, floor_eq (weight_bound i n) hh⟩

#print axioms verified_sound
end SourceKernel
