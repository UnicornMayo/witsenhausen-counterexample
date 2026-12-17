import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-! Integer endpoint arithmetic with directed rounding to 256
binary places. The evaluator uses no native code or floating point. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 2400000
def D : ℤ := 115792089237316195423570985008687907853269984665640564039457584007913129639936
structure R where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

def R.star (a b : R) : R :=
  let x := a.lo*b.lo
  let y := a.lo*b.hi
  let z := a.hi*b.lo
  let w := a.hi*b.hi
  ⟨min (min x y) (min z w) / D, -(-(max (max x y) (max z w)) / D)⟩

instance : Add R := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Sub R := ⟨fun a b => ⟨a.lo-b.hi,a.hi-b.lo⟩⟩
instance : Neg R := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Mul R := ⟨R.star⟩
def R.square (a : R) : R := ⟨0,(a*a).hi⟩
def R.near (a : R) : R := ⟨min 0 a.lo,max 0 a.hi⟩
def R.abs (a : R) : R := ⟨0,max (-a.lo) a.hi⟩
def R.upper (a : R) : R := ⟨0,a.hi⟩
def R.point (n : ℤ) : R := ⟨n,n⟩
def R.c (n : ℤ) : R := R.point (n*1000000)
def R.bin (m n : ℤ) : R := ⟨m*1000000,n*1000000⟩
def R.subset (a b : R) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

noncomputable section
def val (n : ℤ) : ℝ := n / (D:ℝ)
def Hit (a : R) (x : ℝ) := val a.lo ≤ x ∧ x ≤ val a.hi

variable {a b : R} {x y : ℝ} {i j k : ℤ}

theorem val_le (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [D])

theorem Hit.weaken (h : Hit a x) (hs : a.subset b = true) : Hit b x :=
  ⟨(val_le (of_decide_eq_true hs : b.lo ≤ a.lo ∧ a.hi ≤ b.hi).1).trans h.1,
    h.2.trans (val_le (of_decide_eq_true hs : b.lo ≤ a.lo ∧ a.hi ≤ b.hi).2)⟩

theorem Hit.add (h : Hit a x) (k : Hit b y) : Hit (a+b) (x+y) := by
  change val (a.lo+b.lo) ≤ _ ∧ _ ≤ val (a.hi+b.hi)
  simpa only [val,Int.cast_add,add_div] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem Hit.neg (h : Hit a x) : Hit (-a) (-x) := by
  change val (-a.hi) ≤ _ ∧ _ ≤ val (-a.lo)
  simpa only [val,Int.cast_neg,neg_div] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem Hit.sub (h : Hit a x) (k : Hit b y) : Hit (a-b) (x-y) := by
  change val (a.lo-b.hi) ≤ _ ∧ _ ≤ val (a.hi-b.lo)
  simpa only [val,Int.cast_sub,sub_div] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)

private theorem down (h : i ≤ j*k) : val (i / D) ≤ val j * val k := by
  have hd : (0:ℝ) < D := by norm_num [D]
  have hv := (Int.ediv_mul_le i (by decide : D ≠ 0)).trans h
  unfold val
  rw [div_mul_div_comm, div_le_div_iff₀ hd (mul_pos hd hd),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hd.le

private theorem up (h : j*k ≤ i) : val j * val k ≤ val (-(-i / D)) := by
  have hh := down (i := -i) (j := -j) (k := k) (by rw [neg_mul]; exact neg_le_neg h)
  simpa only [val,Int.cast_neg,neg_div,neg_mul,neg_neg] using neg_le_neg hh

private theorem corners {p q r s u v : ℝ} (hx : p ≤ x ∧ x ≤ q) (hy : r ≤ y ∧ y ≤ s)
    (h₁ : u ≤ p*r ∧ p*r ≤ v) (h₂ : u ≤ p*s ∧ p*s ≤ v)
    (h₃ : u ≤ q*r ∧ q*r ≤ v) (h₄ : u ≤ q*s ∧ q*s ≤ v) :
    u ≤ x*y ∧ x*y ≤ v := by
  have step {z : ℝ} (h : u ≤ z*r ∧ z*r ≤ v) (k : u ≤ z*s ∧ z*s ≤ v) :
      u ≤ z*y ∧ z*y ≤ v := by
    rcases le_total 0 z with h₀|h₀
    · exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hy.1 h₀),
        (mul_le_mul_of_nonneg_left hy.2 h₀).trans k.2⟩
    exact ⟨k.1.trans (mul_le_mul_of_nonpos_left hy.2 h₀),
      (mul_le_mul_of_nonpos_left hy.1 h₀).trans h.2⟩
  have hp := step h₁ h₂
  have hq := step h₃ h₄
  rcases le_total 0 y with h₀|h₀
  · exact ⟨hp.1.trans (mul_le_mul_of_nonneg_right hx.1 h₀),
      (mul_le_mul_of_nonneg_right hx.2 h₀).trans hq.2⟩
  exact ⟨hq.1.trans (mul_le_mul_of_nonpos_right hx.2 h₀),
    (mul_le_mul_of_nonpos_right hx.1 h₀).trans hp.2⟩

theorem Hit.mul (h : Hit a x) (k : Hit b y) : Hit (a*b) (x*y) := by
  change Hit (a.star b) _
  apply corners h k <;> constructor
  all_goals first | apply down | apply up
  all_goals simp only [min_le_iff,le_max_iff,le_refl,true_or,or_true]

theorem Hit.sq (h : Hit a x) : Hit a.square (x^2) :=
  ⟨by change val 0 ≤ _; simp [val,sq_nonneg],by rw [_root_.sq];exact (h.mul h).2⟩

theorem Hit.abs (h : Hit a x) : Hit a.abs |x| :=
  ⟨by change val 0 ≤ _;simp [val],by
    have hr := h.neg
    exact abs_le'.mpr ⟨h.2.trans (val_le (le_max_right _ _)),
      hr.2.trans (val_le (le_max_left _ _))⟩⟩

theorem Hit.shrink (h : Hit a x) (hy : 0 ≤ y ∧ y ≤ 1) : Hit a.near (y*x) := by
  have h₀ : val 0 = 0 := by simp [val]
  rcases le_total 0 x with hx|hx
  · exact ⟨(val_le (min_le_left (0:ℤ) a.lo)).trans (h₀.le.trans (mul_nonneg hy.1 hx)),
      (mul_le_of_le_one_left hx hy.2).trans (h.2.trans (val_le (le_max_right _ _)))⟩
  exact ⟨(val_le (min_le_right (0:ℤ) a.lo)).trans (h.1.trans
    (by simpa using mul_le_mul_of_nonpos_right hy.2 hx)),
    (mul_nonpos_of_nonneg_of_nonpos hy.1 hx).trans (h₀.ge.trans (val_le (le_max_left _ _)))⟩

end
end AppendixE.Series.Numeric
