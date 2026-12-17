import CubicSound
import SourceGeometry
import SourceEnds
import Receipts

/-! Source site prices on both sides, including the omitted tail.
For distances above four the last tabulated price is already the
global cap. Each continuous trial is increasing beyond that endpoint.
No additional tail estimates on the minimizing displacement are needed.
-/
namespace AppendixC.Source.Split
open Grid

def clipped (i : ℕ) : ℤ := max (-224) (min 224 (center i))

lemma clipped_tilt (i : ℕ) :
    tilt ((center i:ℝ)/20) = (clipped i:ℝ) / 160 := by
  unfold tilt clipped
  push_cast
  rw [max_div_div_right_of_pos (by norm_num : (0:ℝ) < 160),
      min_div_div_right_of_pos (by norm_num : (0:ℝ) < 160)]
  norm_num
  ring_nf
where
  max_div_div_right_of_pos {a b d : ℝ} (hd : 0 < d) : max a b / d = max (a/d) (b/d) := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h hd.le)]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h hd.le)]
  min_div_div_right_of_pos {a b d : ℝ} (hd : 0 < d) : min a b / d = min (a/d) (b/d) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hd.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hd.le)]

def AIndex (i j : ℕ) : ℕ := (2*(j:ℤ)+clipped i).natAbs

lemma AIndex_lt (i j : ℕ) (hj : j ≤ 320) : AIndex i j < 865 := by
  unfold AIndex clipped
  omega

lemma AIndex_eq (i j : ℕ) :
    (AIndex i j:ℝ) / 160 = |(j:ℝ)/80 + tilt ((center i:ℝ)/20)| := by
  rw [clipped_tilt,AIndex,Nat.cast_natAbs,Int.cast_abs,
    ← abs_of_pos (by norm_num : (0:ℝ) < 160),← abs_div]
  push_cast
  congr 1
  ring

lemma raw_A (i : Pos) (n : Mark) (j : ℕ) (hj : j ≤ 320) (hn : n.val < 25) :
    (nodeCap inputs i.val n.val j:ℝ) ≤
    (mark n.val:ℝ)*10000000 + (j:ℝ)^2*12500 -
      (readAt inputs (39+n.val) (AIndex i.val j):ℝ) := by
  have he : nodeCap inputs i.val n.val j ≤
      mark n.val*10000000 + (j:ℤ)*j*12500 - readAt inputs (39+n.val) (AIndex i.val j) := by
    unfold nodeCap cap
    rw [ite_eq_left hj]
    simp only [ite_eq_left hn]
    exact min_le_right _ _
  rw [sq]
  exact_mod_cast he

lemma raw_C (i : Pos) (n : Mark) (j : ℕ) (hj : j ≤ 320) (hn : 25 ≤ n.val) :
    (nodeCap inputs i.val n.val j:ℝ) ≤ (readAt inputs (39+n.val) j:ℝ) := by
  apply Int.cast_le.mpr
  unfold nodeCap cap
  rw [ite_eq_left hj]
  simp only [ite_eq_right (not_lt_of_ge hn)]
  exact min_le_right _ _

lemma table_A [Grid.Receipts] (i : Pos) (n : Mark) (j : ℕ) (hj : j ≤ 320) (hn : n.val < 25)
    {t : ℝ} (ht : t ≤ 0.46) :
    (nodeCap inputs i.val n.val j:ℝ)/2000000000 ≤
      ((j:ℝ)/80)^2/25 + WA t ((mark n.val:ℝ)/200) -
        (2/25)*t*|(j:ℝ)/80 + tilt ((center i.val:ℝ)/20)| := by
  have hc := CubicBox.actual_cubics.1 n.val hn _ (AIndex_lt i.val j hj) t (by linarith)
  have hprice := Cubic.typeA (mark n.val) (AIndex i.val j) t
  rw [← AIndex_eq]
  unfold WA
  linarith only [hc,hprice,raw_A i n j hj hn]

lemma table_C [Grid.Receipts] (i : Pos) (n : Mark) (j : ℕ) (hj : j ≤ 320) (hn : 25 ≤ n.val)
    {t : ℝ} (ht : t ≤ 1.8) :
    (nodeCap inputs i.val n.val j:ℝ)/2000000000 ≤
      ((j:ℝ)/80)^2/25 + WC t ((mark n.val:ℝ)/200) - (2/25)*t*|(j:ℝ)/80 + 0| := by
  have hc := (CubicBox.actual_cubics.2 n.val hn n.isLt j (by omega) t (by linarith)).2
  have hprice := Cubic.typeC (mark n.val) j t
  rw [add_zero,abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)/80)]
  unfold WC
  linarith only [hc,hprice,raw_C i n j hj hn]

theorem local_high (i : Pos) (n : Mark) (j : ℕ) :
    (nodeCap inputs i.val n.val j:ℝ)/2000000000 ≤ 0.48 := by
  have hh : (nodeCap inputs i.val n.val j:ℝ) ≤ 960000000 :=
    by exact_mod_cast (show nodeCap inputs i.val n.val j ≤ 960000000 from node_le_high _ _ _ _)
  linarith

lemma tail_start [Grid.Receipts] (i : Pos) (n : Mark) :
    (nodeCap inputs i.val n.val 320:ℝ)/2000000000 = 0.48 := by
  rw [← arm_price _ _ _ _ le_rfl,(source_shape Grid.Receipts.shape_check i n).1.last]
  norm_num [high]

theorem local_cap [Grid.Receipts] (i : Pos) (n : Mark) (j : ℕ) :
    (nodeCap inputs i.val n.val j:ℝ)/2000000000 ≤ 0.31 + ((j:ℝ)/80)^2/25 := by
  by_cases hj : j ≤ 320
  · rcases lt_or_ge n.val 25 with hn|hn
    · have htab := table_A i n j hj hn (t:=0) (by norm_num)
      have hmark : (mark n.val:ℝ) ≤ 24 := by
        exact_mod_cast (show mark n.val ≤ 24 by unfold mark; omega)
      unfold WA at htab
      linarith only [hmark,htab]
    · have hb := (CubicBox.actual_cubics.2 n.val hn n.isLt j (by omega) 0 (by norm_num)).1
      linarith only [raw_C i n j hj hn,hb]
  have hj' : (320:ℝ) ≤ j := by exact_mod_cast (le_of_not_ge hj)
  nlinarith only [local_high i n j,hj']

/-- Moving farther away cannot lower the cost of any fixed trial after
the largest allowed displacement. The tilt is arbitrary. -/
lemma growing {a b t : ℝ} (τ c : ℝ) (ht : 0 ≤ t) (ha : t ≤ a) (hb : a ≤ b) :
    a^2/25 + c - (2/25)*t*|a+τ| ≤ b^2/25 + c - (2/25)*t*|b+τ| := by
  have h := abs_add_le (a+τ) (b-a)
  rw [show a+τ+(b-a) = b+τ by ring, abs_of_nonneg (sub_nonneg.mpr hb)] at h
  nlinarith only [mul_le_mul_of_nonneg_left h ht,
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ a+b-2*t by linarith)]

lemma local_table [Grid.Receipts] (i : Pos) (n : Mark) (j : ℕ) (hj : j ≤ 320)
    {t : ℝ} (hT : t ≤ if n.val < 25 then 0.46 else 1.8) :
    (nodeCap inputs i.val n.val j:ℝ)/2000000000 ≤
      ((j:ℝ)/80)^2/25 + (if n.val < 25 then WA t ((mark n.val:ℝ)/200)
        else WC t ((mark n.val:ℝ)/200)) -
      (2/25)*t*|(j:ℝ)/80 + (if n.val < 25 then tilt ((center i.val:ℝ)/20) else 0)| := by
  by_cases hn : n.val < 25
  · simp only [ite_eq_left hn] at *
    exact table_A i n j hj hn hT
  · simp only [ite_eq_right hn] at *
    exact table_C i n j hj (le_of_not_gt hn) hT

theorem local_right [Grid.Receipts] (i : Pos) (n : Mark) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ if n.val < 25 then 0.46 else 1.8) :
    (nodeCap inputs i.val n.val j:ℝ)/2000000000 ≤
      ((j:ℝ)/80)^2/25 + (if n.val < 25 then WA t ((mark n.val:ℝ)/200)
        else WC t ((mark n.val:ℝ)/200)) -
      (2/25)*t*|(j:ℝ)/80 + (if n.val < 25 then tilt ((center i.val:ℝ)/20) else 0)| := by
  by_cases hj : j ≤ 320
  · exact local_table i n j hj hT
  have h0 := local_table i n 320 le_rfl hT
  rw [tail_start] at h0
  apply (local_high i n j).trans
  apply h0.trans
  apply growing _ _ ht
  · split at hT <;> push_cast <;> linarith
  · have hh : (320:ℝ) ≤ j := by exact_mod_cast (le_of_not_ge hj)
    push_cast
    linarith

lemma tilt_neg (x : ℝ) : tilt (-x) = -tilt x := by
  unfold tilt
  rw [neg_div]
  rcases le_total (x/8) (-1.4) with h|h
  · rw [min_eq_left (by linarith),max_eq_right (by norm_num),
        min_eq_right (by linarith),max_eq_left h]
    ring
  rcases le_total (x/8) 1.4 with h'|h'
  · rw [min_eq_right (by linarith),max_eq_right (by linarith),
        min_eq_right h',max_eq_right h]
  · rw [min_eq_right (by linarith),max_eq_left (by linarith),
        min_eq_left h',max_eq_right (by norm_num)]

lemma center_mirror (i : Pos) (n : Mark) :
    center (mirror (i,n)).1.val = -center i.val := by
  simp only [mirror,center]
  omega

theorem local_left [Grid.Receipts] (i : Pos) (n : Mark) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ if n.val < 25 then 0.46 else 1.8) :
    (nodeCap inputs (mirror (i,n)).1.val n.val j:ℝ)/2000000000 ≤
      (-((j:ℝ)/80))^2/25 + (if n.val < 25 then WA t ((mark n.val:ℝ)/200)
        else WC t ((mark n.val:ℝ)/200)) -
      (2/25)*t*|-((j:ℝ)/80) + (if n.val < 25 then tilt ((center i.val:ℝ)/20) else 0)| := by
  have h := local_right (mirror (i,n)).1 n j ht hT
  rw [center_mirror,Int.cast_neg,neg_div,tilt_neg] at h
  rw [neg_sq,← abs_neg (-((j:ℝ)/80) + _),neg_add,neg_neg]
  by_cases hn : n.val < 25
  · simpa only [ite_eq_left hn] using h
  · simpa only [ite_eq_right hn,neg_zero] using h

#print axioms local_right
#print axioms local_left

end AppendixC.Source.Split
