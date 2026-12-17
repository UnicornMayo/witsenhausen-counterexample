import ShapeData
import SourceMass

namespace Packed
open Grid AppendixC.Source.Split
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem source_length : (data[0]?.getD #[]).size ≤ 1601 := by
  simp [data,width]

theorem source_total : massRight data 0 + mu data (-1920) = total := by
  have hsum (k : ℕ) : ((List.range k).map amount).sum =
      ∑ j ∈ Finset.range k, amount j := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp
  have hg : totalMass data = total := by
    have h : (∑ j ∈ Finset.range 3841, amount j) = 1999871702 := by
      rw [← hsum]; exact massOK
    unfold totalMass globalMass mu total
    simp_rw [read]
    rw [Nat.Ico_zero_eq_range]
    exact_mod_cast h
  rw [mass_right]
  have hs := Finset.sum_Ico_consecutive (globalMass data)
    (show (0:ℕ) ≤ 1 by decide) (show 1 ≤ (3841:ℕ) by decide)
  unfold totalMass at hg
  rw [← hs,add_comm] at hg
  simpa [globalMass] using hg

theorem a_test (n : ℕ) (hn : n < 25) : testA n = true := by
  interval_cases n
  · exact testA0
  · exact testA1
  · exact testA2
  · exact testA3
  · exact testA4
  · exact testA5
  · exact testA6
  · exact testA7
  · exact testA8
  · exact testA9
  · exact testA10
  · exact testA11
  · exact testA12
  · exact testA13
  · exact testA14
  · exact testA15
  · exact testA16
  · exact testA17
  · exact testA18
  · exact testA19
  · exact testA20
  · exact testA21
  · exact testA22
  · exact testA23
  · exact testA24

lemma A (n z : ℕ) (hn : n < 25) (hz : z < 865) :
    gain n z ≤ 200000000 ∧ gain n z ≤ 20000000 + 12500*(((z-224)/2)*((z-224)/2)) ∧
    (z < 863 → gain n z ≤ gain n (z+2) ∧
      gain n (z+2) ≤ gain n z + (if z ≤ 304 then 387500 else 1000000)) :=
  of_decide_eq_true (List.all_eq_true.mp (a_test n hn) z (List.mem_range.mpr hz))

lemma C (n j : ℕ) (hn : 25 ≤ n) (hn' : n < 38) (hj : j ≤ 320) :
    (j ≤ 15 → gain n j ≤ 640000000) ∧
    (269 ≤ j → 640000000 ≤ gain n j) ∧ (280 ≤ j → 680000000 ≤ gain n j) ∧
    (15 ≤ j → j < 320 → gain n j ≤ gain n (j+1)) ∧
    (j = 320 → 960000000 ≤ gain n j) := by
  have h := List.all_eq_true.mp testC_ok (n-25) (List.mem_range.mpr (by omega))
  unfold testC at h
  rw [Nat.add_sub_of_le hn] at h
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))

def index (i j : ℕ) := (2*(j:ℤ) + max (-224) (min 224 (center i))).natAbs

lemma inc (n i j : ℕ) (hn : n < 25) (hj : 15 ≤ j) (hj' : j < 320) :
    gain n (index i (j+1)) ≤ gain n (index i j) + 12500*(2*j+1) := by
  have h : index i j < 863 := by unfold index; omega
  have e : index i (j+1) = index i j + 2 ∨ index i (j+1) = index i j ∨
      index i j = index i (j+1) + 2 := by unfold index; omega
  rcases e with e|e|e
  · have h' := ((A _ _ hn (by omega : index i j < 865)).2.2 h).2
    rw [e]
    have hz : index i j ≤ 2*j+224 := by unfold index; omega
    apply h'.trans
    apply Nat.add_le_add_left
    split <;> omega
  · rw [e]; omega
  · have h' := ((A _ _ hn (by omega : index i (j+1) < 865)).2.2 (by omega)).1
    rw [e]; omega

lemma price (n i j : ℕ) (hj : j ≤ 320) :
    samplePrice (arm data i n).price j = cap data i n j := by
  have h := arm_price data i n j hj
  simpa [val,samplePrice,nodeCap,hj] using h

lemma row (i : ℕ) (n : Mark) : rowOK (arm data i n.val).price = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' : j ≤ 320 := by have := List.mem_range.mp hj; omega
  unfold priceOK
  simp only [decide_eq_true_eq,price _ _ _ hj']
  by_cases hn : n.val < 25
  · have hz : index i j < 865 := by unfold index; omega
    obtain ⟨hu,hl,_⟩ := A _ _ hn hz
    have hm : (index i j - 224)/2 ≤ j := by unfold index; omega
    have hsq := Nat.mul_le_mul hm hm
    have he (k : ℕ) : cap data i n.val k = min 960000000
        ((n.val:ℤ)*10000000 + (k:ℤ)*k*12500 - gain n.val (index i k)) := by
      simp [cap,hn,mark,read,gain,index,high]
    rw [he]
    unfold high low
    refine ⟨?_,by omega,?_,?_,?_,?_,?_⟩
    · have h : gain n.val (index i j) ≤ 20000000 + 12500*(j*j) := by omega
      exact le_min (by norm_num) (by nlinarith [show (gain n.val (index i j):ℤ) ≤
        20000000 + 12500*((j:ℤ)*j) by exact_mod_cast h])
    · intro ha
      exact (min_le_right _ _).trans (by
        have hs := Nat.mul_le_mul ha ha
        have hs' : (j:ℤ)*j ≤ 15*15 := by exact_mod_cast hs
        omega)
    · intro ha
      have hs : 269*269 ≤ (j:ℤ)*j := by exact_mod_cast Nat.mul_le_mul ha ha
      omega
    · intro ha
      have hs : 280*280 ≤ (j:ℤ)*j := by exact_mod_cast Nat.mul_le_mul ha ha
      omega
    · intro h1 h2
      rw [price _ _ _ (by omega),he]
      have hd : (gain n.val (index i (j+1)):ℤ) ≤ gain n.val (index i j) +
          12500*(2*(j:ℤ)+1) := by exact_mod_cast inc _ _ _ hn h1 h2
      apply min_le_min le_rfl
      push_cast
      linarith
    · intro h1
      subst j
      norm_num
      omega
  · have hc := C n.val j (by omega) n.isLt hj'
    have he (k : ℕ) : cap data i n.val k = min 960000000 (gain n.val k:ℤ) := by
      simp [cap,hn,read,gain,high]
    rw [he]
    unfold high low
    refine ⟨by omega,by omega,?_,?_,?_,?_,?_⟩
    · intro h; have := hc.1 h; omega
    · intro h; have := hc.2.1 h; omega
    · intro h; have := hc.2.2.1 h; omega
    · intro h1 h2
      rw [price _ _ _ (by omega),he]
      have := hc.2.2.2.1 h1 h2
      omega
    · intro h; have := hc.2.2.2.2 h; omega

theorem shape_check : sourceOK (make data) = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro n _
  rw [data_arm]
  exact row _ n

#print axioms source_length
#print axioms source_total
#print axioms shape_check
end Packed
