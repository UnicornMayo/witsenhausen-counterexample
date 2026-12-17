import EChebyshev

/-! The real bivariate Chebyshev basis of the comparison in Appendix E.
All equal frequencies are collected by addition in a finitely supported
coefficient vector, including coincidences at the zero frequency. -/
noncomputable section
namespace AppendixF.Cheb
open Finset AppendixE.Cheb
set_option maxHeartbeats 180000

abbrev Mode := ℕ × ℕ
abbrev Coeff := Mode →₀ ℝ

def size (p : Coeff) := p.sum (fun _ c => |c|)
def eval (p : Coeff) (x y : ℝ) :=
  p.sum (fun i c => c * T i.1 x * T i.2 y)

theorem size_eq (p : Coeff) : size p = ∑ i ∈ p.support, |p i| := rfl
theorem size_nonneg (p : Coeff) : 0 ≤ size p := sum_nonneg fun _ _ => abs_nonneg _

theorem size_zero : size 0 = 0 := by simp [size]
theorem size_eq_zero_iff (p : Coeff) : size p = 0 ↔ p = 0 := by
  constructor
  · rw [size_eq,sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)]
    intro hp
    ext i
    by_contra hi
    exact hi (abs_eq_zero.mp (hp i (Finsupp.mem_support_iff.mpr hi)))
  · rintro rfl; exact size_zero

theorem eval_zero (x y : ℝ) : eval 0 x y = 0 := by simp [eval]

theorem size_single (i : Mode) (c : ℝ) : size (Finsupp.single i c) = |c| :=
  Finsupp.sum_single_index (h:=fun _ r => |r|) abs_zero
theorem eval_single (i : Mode) (c x y : ℝ) :
    eval (Finsupp.single i c) x y = c * T i.1 x * T i.2 y :=
  Finsupp.sum_single_index (a:=i) (b:=c) (h:=fun j r => r * T j.1 x * T j.2 y) (by simp)

theorem size_support (p : Coeff) {s : Finset Mode} (hp : p.support ⊆ s) :
    size p = ∑ i ∈ s, |p i| :=
  p.sum_of_support_subset hp (fun _ c => |c|) fun _ _ => abs_zero

theorem size_add (p q : Coeff) : size (p+q) ≤ size p + size q := by
  rw [size_support _ Finsupp.support_add,
    size_support p (subset_union_left (s₂:=q.support)),
    size_support q (subset_union_right (s₁:=p.support)),← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

theorem size_add_eq {p q : Coeff} (h : ∀ i : Mode, p i = 0 ∨ q i = 0) :
    size (p+q) = size p + size q := by
  rw [size_support _ Finsupp.support_add,
    size_support p (subset_union_left (s₂:=q.support)),
    size_support q (subset_union_right (s₁:=p.support)),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h i with hi|hi <;> simp [hi]

theorem eval_add (p q : Coeff) (x y : ℝ) :
    eval (p+q) x y = eval p x y + eval q x y :=
  Finsupp.sum_add_index' (f:=p) (g:=q) (h:=fun i c => c * T i.1 x * T i.2 y)
    (by simp) (by intros; simp only [add_mul])

theorem size_smul (r : ℝ) (p : Coeff) : size (r • p) = |r| * size p := by
  rw [size_support _ Finsupp.support_smul,size_eq,mul_sum]
  simp only [Finsupp.smul_apply,smul_eq_mul,abs_mul]

theorem eval_smul (r : ℝ) (p : Coeff) (x y : ℝ) :
    eval (r • p) x y = r * eval p x y := by
  unfold eval
  rw [(r • p).sum_of_support_subset Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.sum,Finsupp.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem eval_bound (p : Coeff) (x y : ℝ) : |eval p x y| ≤ size p := by
  unfold eval size Finsupp.sum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (bound _ _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (bound _ _))

theorem size_sum {ι : Type*} (s : Finset ι) (p : ι → Coeff) :
    size (∑ i ∈ s, p i) ≤ ∑ i ∈ s, size (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,size_zero,le_refl]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (size_add _ _).trans (add_le_add (le_refl _) ih)

theorem eval_sum {ι : Type*} (s : Finset ι) (p : ι → Coeff) (x y : ℝ) :
    eval (∑ i ∈ s, p i) x y = ∑ i ∈ s, eval (p i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,eval_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,eval_add,ih]

#print axioms eval_bound
#print axioms size_smul
end AppendixF.Cheb
