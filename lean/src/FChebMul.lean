import FCheb

/-! Product in the basis. Each pair contributes one quarter of its
coefficient to the four choices of sum or absolute difference. -/
noncomputable section
namespace AppendixF.Cheb
open Finset AppendixE.Cheb
set_option maxHeartbeats 1400000

def diff (i j : ℕ) := i-j+(j-i)

def pair (i j : Mode) (c : ℝ) : Coeff :=
  (Finsupp.single (i.1 + j.1,i.2 + j.2) (c/4) +
   Finsupp.single (i.1 + j.1,diff i.2 j.2) (c/4)) +
  (Finsupp.single (diff i.1 j.1,i.2 + j.2) (c/4) +
   Finsupp.single (diff i.1 j.1,diff i.2 j.2) (c/4))

def mul (p q : Coeff) : Coeff :=
  ∑ i ∈ p.support, ∑ j ∈ q.support, pair i j (p i * q j)

theorem eval_pair (i j : Mode) (c x y : ℝ) :
    eval (pair i j c) x y = c * (T i.1 x * T i.2 y) * (T j.1 x * T j.2 y) := by
  simp only [pair,eval_add,eval_single,diff]
  rw [show c * (T i.1 x * T i.2 y) * (T j.1 x * T j.2 y) =
    (c/4) * (2*T i.1 x*T j.1 x) * (2*T i.2 y*T j.2 y) by ring,
    product,product]
  ring

theorem size_pair (i j : Mode) (c : ℝ) : size (pair i j c) ≤ |c| := by
  unfold pair
  refine (size_add _ _).trans ((add_le_add (size_add _ _) (size_add _ _)).trans_eq ?_)
  simp only [size_single,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem eval_mul (p q : Coeff) (x y : ℝ) :
    eval (mul p q) x y = eval p x y * eval q x y := by
  simp only [mul,eval_sum,eval_pair]
  rw [eval,eval,Finsupp.sum,Finsupp.sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem size_mul (p q : Coeff) : size (mul p q) ≤ size p * size q := by
  unfold mul
  refine (size_sum _ _).trans ?_
  rw [size_eq,size_eq,sum_mul]
  apply sum_le_sum
  intro i _
  refine (size_sum _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => (size_pair i j (p i * q j)).trans_eq (abs_mul _ _)

#print axioms eval_mul
#print axioms size_mul
end AppendixF.Cheb
