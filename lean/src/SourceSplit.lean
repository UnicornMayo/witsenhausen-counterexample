import Source
import IntegerGrid

/-!
Verification of the high-gap branch of the actual Grid.source function.
Rows are capped at the last price. In particular no assumptions about
the relative ordering of different labels are needed.
-/
namespace AppendixC.Source.Split
open Grid

def val (p : Row) (i : ℕ) : ℤ := (p[min i 320]?.getD high)

structure Good (p : Row) : Prop where
  early : ∀ i, i ≤ 15 → val p i ≤ 640000000
  late : ∀ i, 269 ≤ i → 640000000 ≤ val p i
  ordered : ∀ i j, 15 ≤ i → i ≤ j → val p i ≤ val p j
  cap : ∀ i, val p i ≤ high
  last : val p 320 = high

lemma Good.tail {p : Row} (h : Good p) {i : ℕ} (hi : 320 ≤ i) : val p i = high := by
  simpa only [val,min_eq_right hi,min_self] using h.last

/-- A numeric bisection invariant. No monotonicity is needed until
extending the bracket inequalities to a pointwise partition. -/
lemma bracket (p q : Row) (w n l h : ℕ)
    (hl : val p l ≤ val q (w-l)) (hh : val q (w-h) ≤ val p h)
    (hne : l < h) (hwidth : h-l ≤ 2^n) :
    let t := bisect p q w n l h
    l ≤ t ∧ t < h ∧ val p t ≤ val q (w-t) ∧ val q (w-(t+1)) ≤ val p (t+1) := by
  induction n generalizing l h with
  | zero =>
    simp only [pow_zero] at hwidth
    have he : l+1 = h := by omega
    simp only [bisect]
    exact ⟨le_rfl,hne,hl,he.symm ▸ hh⟩
  | succ n ih =>
    simp only [bisect]
    split
    next hdone =>
      have he : l+1 = h := by omega
      exact ⟨le_rfl,hne,hl,he.symm ▸ hh⟩
    next hnot =>
      rw [pow_succ] at hwidth
      let m := (l+h)/2
      have hlm : l < m := by unfold m; omega
      have hmh : m < h := by unfold m; omega
      split
      next hmid =>
        have hw : h-m ≤ 2^n := by unfold m; omega
        obtain ⟨ha,hb,hc,hd⟩ := ih m h hmid hh hmh hw
        exact ⟨hlm.le.trans ha,hb,hc,hd⟩
      next hmid =>
        have hw : m-l ≤ 2^n := by unfold m; omega
        obtain ⟨ha,hb,hc,hd⟩ := ih l m hl (le_of_not_ge hmid) hlm hw
        exact ⟨ha,hb.trans hmh,hc,hd⟩

lemma bracket_at {p q : Row} (hp : Good p) (hq : Good q) {w : ℕ}
    (hw : 288 ≤ w) (hw' : w ≤ 640) :
    let t := bisect p q w 10 15 (w-15)
    15 ≤ t ∧ t < w-15 ∧ val p t ≤ val q (w-t) ∧ val q (w-(t+1)) ≤ val p (t+1) := by
  apply bracket
  · exact (hp.early 15 le_rfl).trans (hq.late _ (by omega))
  · exact (hq.early _ (by omega)).trans (hp.late _ (by omega))
  · omega
  · norm_num; omega

def pivot (p q : Row) (k : ℕ) :=
  if k ≥ 160 then 320 else bisect p q (4*k) 10 15 (4*k-15)
def reversePivot (p q : Row) (k : ℕ) :=
  if k ≥ 160 then 320 else min (4*k-pivot p q k-1) 320

lemma split_pointwise {p q : Row} (hp : Good p) (hq : Good q) {k : ℕ}
    (hk : 72 ≤ k) {j : ℕ} (hj : j < 4*k) :
    high - min (val p j) (val q (4*k-j)) =
      (if j ≤ min (pivot p q k) 320 then high - val p j else 0) +
      (if 4*k-j ≤ reversePivot p q k then high - val q (4*k-j) else 0) := by
  unfold reversePivot pivot
  by_cases h : k ≥ 160
  · simp only [ite_eq_left h,min_self]
    by_cases hj' : j ≤ 320
    · rw [hq.tail (by omega), min_eq_left (hp.cap j), ite_eq_left hj']
      simp
    · rw [hp.tail (by omega), min_eq_right (hq.cap _), ite_eq_right hj']
      by_cases hj'' : 4*k-j ≤ 320
      · simp [hj'']
      · simp [hj'',hq.tail (i:=4*k-j) (by omega)]
  simp only [ite_eq_right h]
  let t := bisect p q (4*k) 10 15 (4*k-15)
  obtain ⟨ht,ht',hleft,hright⟩ := bracket_at hp hq (w:=4*k) (by omega) (by omega)
  change high - min (val p j) (val q (4*k-j)) =
    (if j ≤ min t 320 then high - val p j else 0) +
    (if 4*k-j ≤ min (4*k-t-1) 320 then high - val q (4*k-j) else 0)
  by_cases hjt : j ≤ t
  · have hcomp : val p j ≤ val q (4*k-j) := by
      by_cases hjs : j ≤ 15
      · exact (hp.early j hjs).trans (hq.late _ (by omega))
      · exact (hp.ordered j t (by omega) hjt).trans
          (hleft.trans (hq.ordered _ _ (by unfold t at *; omega) (by unfold t at *; omega)))
    rw [min_eq_left hcomp,ite_eq_right (show ¬ 4*k-j ≤ min (4*k-t-1) 320 by omega),add_zero]
    split
    · rfl
    · rw [hp.tail (i:=j) (by omega),sub_self]
  · have hcomp : val q (4*k-j) ≤ val p j := by
      by_cases hjs : 4*k-j ≤ 15
      · exact (hq.early _ hjs).trans (hp.late _ (by omega))
      · exact (hq.ordered _ (4*k-(t+1)) (by omega) (by omega)).trans
          (hright.trans (hp.ordered _ _ (by unfold t at *; omega) (by unfold t at *; omega)))
    rw [min_eq_right hcomp,ite_eq_right (show ¬ j ≤ min t 320 by omega),zero_add]
    split
    · rfl
    · rw [hq.tail (i:=4*k-j) (by omega),sub_self]

/-- Prefix discount identities in the shared global coordinates. -/
def Cumulative (x : Arm) (w : ℕ) (index : ℕ → ℕ) (mass : ℕ → ℤ) : Prop :=
  ∀ b ≤ 320, b < w → (x.disc[b]?.getD 0) =
    ∑ j ∈ Finset.Ico 1 w, (if index j ≤ b then high - val x.price (index j) else 0) * mass j

theorem high_source (x y : Arm) (k : ℕ) (mass : ℕ → ℤ)
    (hg : 18*((k:ℤ)+1) ≤ x.r+y.r+200) (hk : 72 ≤ k)
    (hx : Good x.price) (hy : Good y.price)
    (hl : Cumulative x (4*k) id mass)
    (hr : Cumulative y (4*k) (fun j => 4*k-j) mass) :
    source x y k (∑ j ∈ Finset.Ico 1 (4*k), mass j) =
      ∑ j ∈ Finset.Ico 1 (4*k), min (val x.price j) (val y.price (4*k-j)) * mass j := by
  unfold source
  rw [ite_eq_right (not_lt_of_ge hg)]
  change high * _ - (x.disc[min (pivot x.price y.price k) 320]?.getD 0) -
    (y.disc[reversePivot x.price y.price k]?.getD 0) = _
  have hrev : reversePivot x.price y.price k ≤ 320 := by
    unfold reversePivot; split <;> omega
  have hlb : min (pivot x.price y.price k) 320 < 4*k := by
    unfold pivot
    split
    · omega
    · have hb := bracket_at hx hy (w:=4*k) (by omega) (by omega)
      dsimp at hb
      omega
  have hrb : reversePivot x.price y.price k < 4*k := by
    unfold reversePivot; split <;> omega
  rw [hl _ (min_le_right _ _) hlb,hr _ hrev hrb,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [id_eq]
  rw [← sub_mul,← sub_mul]
  exact congrArg (· * mass j) (by linarith only [split_pointwise hx hy hk (Finset.mem_Ico.mp hj).2])

end AppendixC.Source.Split
