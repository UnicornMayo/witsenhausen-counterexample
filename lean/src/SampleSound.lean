import LatticeGrid
import SampleCheck

namespace BinaryBox
open Real AppendixC
set_option maxHeartbeats 1000000

theorem Mpos : 0 < M := by decide
theorem grow_le {i : ℤ} {z : ℝ} (hi : 0 ≤ i) (hz : (i:ℝ)/(M:ℝ) ≤ exp z) (n : ℕ) :
    0 ≤ grow i n ∧ (grow i n : ℝ)/(M:ℝ) ≤ exp (2^n*z) := by
  have hm := Mpos
  have hr : (0:ℝ) < M := by exact_mod_cast hm
  induction n with
  | zero => simpa [grow]
      using (show 0 ≤ i ∧ (i:ℝ)/(M:ℝ) ≤ exp z from ⟨hi,hz⟩)
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih
    let v := grow i n
    have h : ((v*v/M:ℤ):ℝ) * M ≤ (v:ℝ)*v := by
      exact_mod_cast Int.ediv_mul_le (v*v) hm.ne'
    have hv : 0 ≤ (v:ℝ) := by exact_mod_cast hp
    constructor
    · exact Int.ediv_nonneg (Int.mul_nonneg hp hp) hm.le
    calc
      _ ≤ ((v:ℝ)/(M:ℝ))^2 := by
        change ((v*v/M:ℤ):ℝ)/(M:ℝ) ≤ _
        field_simp
        nlinarith only [h]
      _ ≤ (exp (2^n*z))^2 := pow_le_pow_left₀ (by positivity) hq _
      _ = _ := by rw [sq, ← exp_add]; congr 1; ring

theorem lower_le (x : ℚ) : (lower x : ℝ) ≤ exp x := by
  have hr : (0:ℝ) < M := by exact_mod_cast Mpos
  let b := ((x/2^80 + 1)*R)
  have ht : (max 0 b.floor : ℤ) / (M:ℝ) ≤ exp ((x:ℝ)/2^80) := by
    rw [div_le_iff₀ hr, Int.cast_max, Int.cast_zero]
    apply max_le (by positivity)
    have h : ((b.floor:ℤ):ℝ) ≤ (b:ℝ) := by exact_mod_cast Int.floor_le b
    apply h.trans
    dsimp [b,R]
    push_cast
    exact mul_le_mul_of_nonneg_right (add_one_le_exp _) hr.le
  have hh := (grow_le (le_max_left _ _) ht 80).2
  rw [show (2:ℝ)^80*((x:ℝ)/2^80) = x by field_simp] at hh
  simpa only [lower, b, R, Rat.cast_div, Rat.cast_intCast] using hh

theorem upper_le (x : ℚ) (h : 0 < lower (-x)) :
    exp (x:ℝ) ≤ ((1 / lower (-x):ℚ):ℝ) := by
  have hp : (0:ℝ) < lower (-x) := by exact_mod_cast h
  have he := one_div_le_one_div_of_le hp (lower_le (-x))
  simpa only [Rat.cast_neg, exp_neg, one_div, inv_inv, Rat.cast_inv, Rat.cast_one] using he

theorem pi_bounds : (qLo:ℝ) ≤ √(2*π) ∧ √(2*π) ≤ (qHi:ℝ) := by
  rw [le_sqrt (by norm_num [qLo]) (by positivity), sqrt_le_iff]
  norm_num [qLo,qHi]
  constructor
  · linarith only [pi_gt_d20]
  · linarith only [pi_lt_d20]

theorem interval {x z : ℚ} (a : Bool) (hu : 0 < lower (-x)) (hw : 0 < lower (-z)) :
    let w := exp (x:ℝ) + if a then exp (z:ℝ) else 0
    (0 < w ∧ ((lower x + if a then lower z else 0 : ℚ):ℝ) ≤ w ∧
      w ≤ ((1/lower (-x) + if a then 1/lower (-z) else 0 : ℚ):ℝ)) := by
  cases a
  · simpa using (show 0 < exp (x:ℝ) ∧ (lower x:ℝ) ≤ exp x ∧
          exp (x:ℝ) ≤ ((1/lower (-x):ℚ):ℝ) from ⟨exp_pos _,lower_le x,upper_le x hu⟩)
  · simp only [↓reduceIte, Rat.cast_add]
    exact ⟨by positivity, add_le_add (lower_le x) (lower_le z),
      add_le_add (upper_le x hu) (upper_le z hw)⟩

theorem sandwich (a : Bool) (x z N : ℚ) (v : ℤ) (hv : 0 < v)
    (hu : 0 < lower (-x)) (hw : 0 < lower (-z))
    (hl : (v:ℚ)*(1/lower (-x) + if a then 1/lower (-z) else 0)*qHi ≤ N)
    (hh : N < ((v:ℚ)+1)*(lower x + if a then lower z else 0)*qLo) :
    ⌊(N:ℝ) / √(2*π) / (exp (x:ℝ) + if a then exp (z:ℝ) else 0)⌋ = v := by
  obtain ⟨hp,lo,hi⟩ := interval a hu hw
  have vv : 0 < (v:ℝ) := by exact_mod_cast hv
  have hQ : 0 < (qLo:ℝ) := by norm_num [qLo]
  have hr : 0 < √(2*π) := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ hp, le_div_iff₀ hr, div_lt_iff₀ hp, div_lt_iff₀ hr]
  constructor
  · have hr' := (Rat.cast_le (K:=ℝ)).mpr hl
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_intCast] at hr'
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hi vv.le) pi_bounds.2 hr.le
      (mul_nonneg vv.le (hp.le.trans hi))).trans hr'
  · have hr' := (Rat.cast_lt (K:=ℝ)).mpr hh
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_intCast] at hr'
    exact hr'.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left lo (by positivity))
      pi_bounds.1 hQ.le (by positivity))

theorem stamp {a : Bool} {d y : ℚ} {v : ℤ} (hd : 0 < d)
    (h : check a d y v = true) : 0 < v ∧ ⌊sample a Grid.scale (d:ℝ) y⌋ = v := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hv,hu,hw,hl,hh⟩ := h
  refine ⟨hv,?_⟩
  have hz := sandwich a _ _ _ v hv hu hw hl hh
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  rw [sample_reciprocal a hdr]
  simp only [damp,slope,num] at hz
  push_cast at hz
  simpa only [Grid.scale,Tilt.damp,Tilt.star,Tilt.slopeBase] using hz
end BinaryBox

namespace BinaryBox
open AppendixC Grid

theorem good_floors (t : Rows) (h : audit t = true) :
    ∀ k : ℕ, 72 ≤ k → k < 160 → ∀ j : ℕ, j < 2 → ∀ n : ℤ, -32 ≤ n → n ≤ 32 →
    0 < pick t k j n ∧
    ⌊sample (decide (j=0)) scale (displacement k) (n/12)⌋ = pick t k j n := by
  intro k hk hk' j hj n hn hn'
  simp only [audit, List.all_eq_true, List.mem_range] at h
  have he := h (k-72) (by omega) j hj (n+32).toNat (by omega)
  have hr : (↑(k-72:ℕ)+72:ℚ) = (k:ℚ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hq : (↑(n+32).toNat - 32:ℚ) = (n:ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [hr,hq] at he
  have hd : 0 < k := by omega
  have hh := stamp (by positivity) he
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat, displacement, pick]
    using hh

theorem good_samples (t : Rows) (h : audit t = true) : ValidSamples t := by
  intro k hk hk' j hj n hn hn'
  obtain ⟨hv,hf⟩ := good_floors t h k hk hk' j hj n hn hn'
  exact ⟨hv,(Int.floor_eq_iff.mp hf).1⟩
#print axioms good_samples
end BinaryBox
